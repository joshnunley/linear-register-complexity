import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Linearizing a permutation program over any field

See the companion paper and Cameron, Fairbairn and Gadouleau (2014), Section 1. The state has one coordinate per register.
A letter specifies the only register allowed to change. The group problem uses permutations
of the whole state. Over finite fields arbitrary steps also suffice
for comparing programs with invertible targets. The schedule is fixed for all inputs.

The proof uses surjectivity onto the unchanged and finalized coordinates
at each cut. It does not use the singular-target or approximation theorems.
-/

noncomputable section
namespace RegisterFast

variable {ι K : Type} [Field K]
abbrev State (ι K : Type) := ι → K

/-- Time-ordered program semantics. T and A map original inputs to states. -/
def Run {S : Type} (allowed : ι → (S → S) → Prop) :
    List ι → (S → S) → (S → S) → Prop
  | [], T, A => T = A
  | i :: w, T, A => ∃ F, allowed i F ∧ Run allowed w (F ∘ T) A

def Write {α : Type} (i : ι) (F : State ι α → State ι α) : Prop :=
  Function.Bijective F ∧ ∀ x j, j ≠ i → F x j = x j

def LinearWrite (i : ι) (F : State ι K → State ι K) : Prop :=
  Write i F ∧ ∃ L : State ι K ≃ₗ[K] State ι K, F = ⇑L

def Active {S : Type} (allowed : ι → (S → S) → Prop)
    (i : ι) (F : S → S) : Prop := allowed i F ∧ F ≠ id

/-- At each cut, all unchanged input and finalized output coordinates
can be prescribed at once, with the same values at untouched positions. -/
def Fits {α : Type} (T A : State ι α → State ι α) (w : List ι) : Prop :=
  ∀ p s : List ι, p ++ s = w → ∀ y : State ι α, ∃ x,
    (∀ j, j ∉ p → T x j = y j) ∧ (∀ j, j ∉ s → A x j = y j)

section Plain
variable {α : Type} {w : List ι} {T A : State ι α → State ι α}

lemma unchanged (h : Run Write w T A) {j : ι} (hj : j ∉ w) (x : State ι α) :
    A x j = T x j := by
  induction w generalizing T with
  | nil => rw [Run] at h; rw [h]
  | cons i w ih =>
    rw [Run] at h
    obtain ⟨F, hF, h⟩ := h
    simp only [List.mem_cons, not_or] at hj
    exact (ih h hj.2).trans (hF.2 (T x) j hj.1)

theorem necessary (h : Run Write w T A) (hT : Function.Surjective T) :
    Fits T A w := by
  induction w generalizing T with
  | nil =>
    rw [Run] at h
    intro p s _ y
    obtain ⟨x, rfl⟩ := hT y
    exact ⟨x, fun _ _ => rfl, fun _ _ => by rw [h]⟩
  | cons i w ih =>
    intro p s he y
    cases p with
    | nil =>
      simp only [List.nil_append] at he
      subst s
      obtain ⟨x, rfl⟩ := hT y
      exact ⟨x, fun _ _ => rfl, fun _ hj => unchanged h hj x⟩
    | cons k p =>
      rw [Run] at h
      obtain ⟨F, hF, h⟩ := h
      obtain ⟨rfl, hw⟩ := List.cons.inj he
      obtain ⟨x, h₁, h₂⟩ := ih h (hF.1.2.comp hT) p s hw y
      refine ⟨x, ?_, h₂⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      exact (hF.2 (T x) j hj.1).symm.trans (h₁ j hj.2)

lemma Fits.initial (h : Fits T A w) : Function.Surjective T := by
  intro y
  obtain ⟨x, h₁, _⟩ := h [] w rfl y
  exact ⟨x, funext fun j => h₁ j (by simp)⟩

lemma Fits.fixed (h : Fits T A w) (hA : Function.Injective A)
    {j : ι} (hj : j ∉ w) (x : State ι α) : T x j = A x j := by
  obtain ⟨z, h₁, h₂⟩ := h w [] (List.append_nil w) (A x)
  have : z = x := hA (funext fun k => h₂ k (by simp))
  subst z
  exact h₁ j hj

end Plain

/-- A coordinate that leaves the decreasing suffix support first. -/
private lemma firstExit (P : ι → Prop) (w : List ι)
    (hne : ∃ j, P j) (hw : ∀ j, P j → j ∈ w) :
    ∃ c, P c ∧ ∀ p s : List ι, p ++ s = w → c ∈ s → ∀ j, P j → j ∈ s := by
  classical
  induction w with
  | nil =>
    obtain ⟨j, hj⟩ := hne
    exact False.elim (List.not_mem_nil (hw j hj))
  | cons a w ih =>
    by_cases ht : ∀ j, P j → j ∈ w
    · obtain ⟨c, hc, hs⟩ := ih ht
      refine ⟨c, hc, ?_⟩
      intro p s he hcs
      cases p with
      | nil => rw [List.nil_append] at he; rwa [he]
      | cons k p => exact hs p s (List.cons.inj he).2 hcs
    · obtain ⟨c, hnc⟩ := Classical.not_forall.mp ht
      have hc : P c := Classical.byContradiction fun h => hnc fun h' => (h h').elim
      refine ⟨c, hc, ?_⟩
      intro p s he hcs
      cases p with
      | nil => rw [List.nil_append] at he; rwa [he]
      | cons k p =>
        have hcw : c ∈ w := (List.cons.inj he).2 ▸ List.mem_append_right p hcs
        exact (hnc fun _ => hcw).elim

abbrev Auto (ι K : Type) [Field K] := State ι K ≃ₗ[K] State ι K
abbrev Form (ι K : Type) [Field K] := State ι K →ₗ[K] K

def row (A : Auto ι K) (j : ι) : Form ι K :=
  (LinearMap.proj j).comp A.toLinearMap

/-- Directions along which the requirements at a cut do not change.
R specifies the input coordinates still protected before the prefix. -/
def Quiet (T A : Auto ι K) (R : ι → Prop) (p s : List ι) (x : State ι K) : Prop :=
  (∀ j, R j → j ∉ p → T x j = 0) ∧ (∀ j, j ∉ s → A x j = 0)

def Hits (T A : Auto ι K) (R : ι → Prop) (p s : List ι) (g : Form ι K) : Prop :=
  (∃ x, x ≠ 0 ∧ Quiet T A R p s x) → ∃ x, Quiet T A R p s x ∧ g x ≠ 0

/-- Correct the first cut without losing any later hit, even over F₂. -/
private lemma prependHit (T A : Auto ι K) (R : ι → Prop) (w : List ι)
    (g : Form ι K) (hg : ∀ p s, p ++ s = w → p ≠ [] → Hits T A R p s g) :
    ∃ f, ∀ p s, p ++ s = w → Hits T A R p s f := by
  classical
  by_cases h : Hits T A R [] w g
  · refine ⟨g, ?_⟩
    intro p s he
    by_cases hp : p = []
    · subst p
      rw [List.nil_append] at he
      rwa [he]
    · exact hg p s he hp
  unfold Hits at h
  have hne : ∃ x, x ≠ 0 ∧ Quiet T A R [] w x :=
    Classical.byContradiction fun hn => h fun t => (hn t).elim
  obtain ⟨x, hx, hQ⟩ := hne
  have hxg : g x = 0 := Classical.byContradiction fun hn => h fun _ => ⟨x, hQ, hn⟩
  have hnz : ∃ j, A x j ≠ 0 := by
    by_contra hn
    apply hx
    apply A.injective
    rw [map_zero]
    exact funext fun j => Classical.byContradiction fun h' => hn ⟨j, h'⟩
  have hsupp : ∀ j, A x j ≠ 0 → j ∈ w :=
    fun j hn => Classical.byContradiction fun h' => hn (hQ.2 j h')
  obtain ⟨c, hc, hexit⟩ := firstExit _ w hnz hsupp
  refine ⟨g + row A c, ?_⟩
  intro p s he existsQuiet
  by_cases hcs : c ∈ s
  · refine ⟨x, ⟨fun j hj _ => hQ.1 j hj (by simp), ?_⟩, ?_⟩
    · intro j hj
      exact Classical.byContradiction fun h' => hj (hexit p s he hcs j h')
    · change g x + A x c ≠ 0
      rwa [hxg, zero_add]
  · have hp : p ≠ [] := by
      intro hp
      subst p
      rw [List.nil_append] at he
      exact hcs (he.symm ▸ hsupp c hc)
    obtain ⟨z, hz, hzg⟩ := hg p s he hp existsQuiet
    refine ⟨z, hz, ?_⟩
    change g z + A z c ≠ 0
    rwa [hz.2 c hcs, add_zero]

theorem simultaneous (T A : Auto ι K) (R : ι → Prop) (w : List ι) :
    ∃ f, ∀ p s, p ++ s = w → Hits T A R p s f := by
  induction w generalizing R with
  | nil =>
    apply prependHit T A R [] 0
    intro p s he hp
    exact (hp (List.append_eq_nil_iff.mp he).1).elim
  | cons a w ih =>
    obtain ⟨g, hg⟩ := ih (fun j => R j ∧ j ≠ a)
    apply prependHit T A R (a :: w) g
    intro p s he hp
    cases p with
    | nil => exact (hp rfl).elim
    | cons k p =>
      obtain ⟨rfl, hw⟩ := List.cons.inj he
      simpa only [Hits, Quiet, List.mem_cons, not_or, and_imp] using hg p s hw

variable [Finite ι]

/-- While i remains available, omitting its value leaves a free direction.
The two sets of fixed coordinates overlap only where T and A agree. -/
private lemma spare (T A : Auto ι K) (i : ι) (p s : List ι) (hi : i ∈ s)
    (h : Fits T A (i :: (p ++ s))) :
    ∃ x, x ≠ 0 ∧ Quiet T A (fun j => j ≠ i) p s x := by
  classical
  let M : State ι K →ₗ[K] State ι K :=
    LinearMap.pi fun j => if j = i then 0 else if j ∈ p then row A j else row T j
  have formula (x : State ι K) (j) : M x j =
      if j = i then 0 else if j ∈ p then A x j else T x j := by
    dsimp only [M]
    rw [LinearMap.pi_apply]
    split
    · rfl
    · split <;> rfl
  have hn : ¬ Function.Injective M := by
    intro hinj
    obtain ⟨z, he⟩ := LinearMap.surjective_of_injective hinj 1
    have hzi := congrFun he i
    simp [formula] at hzi
  obtain ⟨x, y, he, hxy⟩ := Function.not_injective_iff.mp hn
  refine ⟨x-y, sub_ne_zero.mpr hxy, ?_, ?_⟩
  · intro j hji hjp
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    simpa [formula, hji, hjp] using congrFun he j
  · intro j hjs
    have hji : j ≠ i := fun hj => hjs (hj.symm ▸ hi)
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    by_cases hjp : j ∈ p
    · simpa [formula, hji, hjp] using congrFun he j
    · have hj : j ∉ i :: (p ++ s) := by simp [hji, hjp, hjs]
      rw [← h.fixed A.injective hj x, ← h.fixed A.injective hj y]
      simpa [formula, hji, hjp] using congrFun he j

/-- Synthesize a new row on original inputs. The initial cut of the
shorter problem then certifies the new linear map is onto. -/
private lemma next (T A : Auto ι K) (i : ι) (w : List ι) (h : Fits T A (i :: w)) :
    ∃ B : Auto ι K, (∀ x j, j ≠ i → B x j = T x j) ∧ Fits B A w := by
  classical
  obtain ⟨g, hg⟩ := simultaneous T A (fun j => j ≠ i) w
  let f : Form ι K := if i ∈ w then g else row A i
  let B : State ι K →ₗ[K] State ι K :=
    LinearMap.pi fun j => if j = i then f else row T j
  have off : ∀ x j, j ≠ i → B x j = T x j := by
    intro x j hj
    dsimp only [B]
    rw [LinearMap.pi_apply, if_neg hj]
    rfl
  have onRow (x) : B x i = f x := by
    simp [B]
  have hb : Fits B A w := by
    intro p s he y
    have he' : (i :: p) ++ s = i :: w := by rw [List.cons_append, he]
    obtain ⟨x, ht, ha⟩ := h (i :: p) s he' y
    by_cases hp : i ∈ p
    · refine ⟨x, ?_, ha⟩
      intro j hj
      have hji : j ≠ i := fun h' => hj (h'.symm ▸ hp)
      rw [off x j hji]
      exact ht j (by simp [hji, hj])
    by_cases hs : i ∈ s
    · have hiw : i ∈ w := he ▸ List.mem_append_right p hs
      have had : Fits T A (i :: (p ++ s)) := by rwa [he]
      obtain ⟨z, hz, hn⟩ := hg p s he (spare T A i p s hs had)
      let a := (y i - g x) / g z
      refine ⟨x + a • z, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [onRow]
          simp only [f, if_pos hiw, map_add, map_smul, smul_eq_mul, a,
            div_mul_cancel₀ _ hn, add_sub_cancel]
        · rw [off _ j hji, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
              hz.1 j hji hj, smul_zero, add_zero]
          exact ht j (by simp [hji, hj])
      · intro j hj
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hz.2 j hj,
          smul_zero, add_zero]
        exact ha j hj
    · have hiw : i ∉ w := by rw [← he]; simp [hp, hs]
      refine ⟨x, ?_, ha⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [onRow]
        simp only [f, if_neg hiw]
        exact ha i hs
      · rw [off x j hji]
        exact ht j (by simp [hji, hj])
  have bij : Function.Bijective B :=
    ⟨LinearMap.injective_iff_surjective.mpr hb.initial, hb.initial⟩
  exact ⟨LinearEquiv.ofBijective B bij, off, hb⟩

/-- The same cut condition suffices with linear permutations at every step. -/
theorem sufficient (T A : Auto ι K) (w : List ι) (h : Fits T A w) :
    Run LinearWrite w T A := by
  induction w generalizing T with
  | nil =>
    rw [Run]
    exact funext fun x => funext fun j => h.fixed A.injective (by simp) x
  | cons i w ih =>
    obtain ⟨B, hoff, hb⟩ := next T A i w h
    let L := T.symm.trans B
    rw [Run]
    refine ⟨L, ⟨⟨L.bijective, ?_⟩, L, rfl⟩, ?_⟩
    · intro x j hj
      change B (T.symm x) j = x j
      rw [hoff _ j hj, T.apply_symm_apply]
    · have hl : ⇑L ∘ ⇑T = ⇑B := by
        funext x
        change B (T.symm (T x)) = B x
        rw [T.symm_apply_apply]
      rw [hl]
      exact ih B hb


section Programs
omit [Finite ι]
variable {S : Type} {P Q : ι → (S → S) → Prop} {w : List ι} {T A : S → S}

lemma Run.weaken (h : Run P w T A) (hp : ∀ i F, P i F → Q i F) :
    Run Q w T A := by
  induction w generalizing T with
  | nil => exact h
  | cons i w ih =>
    rw [Run] at h ⊢
    obtain ⟨F, hF, hr⟩ := h
    exact ⟨F, hp i F hF, ih hr⟩

lemma Run.trim (h : Run P w T A) :
    ∃ v, v.Sublist w ∧ Run (Active P) v T A := by
  classical
  induction w generalizing T with
  | nil => exact ⟨[], List.Sublist.refl _, h⟩
  | cons i w ih =>
    rw [Run] at h
    obtain ⟨F, hF, hr⟩ := h
    obtain ⟨v, hv, hrun⟩ := ih hr
    by_cases hid : F = id
    · subst F
      exact ⟨v, hv.cons i, hrun⟩
    · refine ⟨i :: v, hv.cons_cons i, ?_⟩
      rw [Run]
      exact ⟨F, ⟨hF, hid⟩, hrun⟩
end Programs

/-- Exact signature comparison when identity instructions are allowed. -/
theorem same_schedule (A : Auto ι K) (w : List ι) :
    Run Write w id A ↔ Run LinearWrite w id A := by
  constructor
  · intro h
    exact sufficient (LinearEquiv.refl K (State ι K)) A w
      (necessary h Function.surjective_id)
  · exact fun h => h.weaken fun _ _ hf => hf.1

/-- For nonidentity instructions only, one can delete letters and keep
the linear program on the resulting subsequence. -/
theorem subprogram (A : Auto ι K) (w : List ι) (h : Run (Active Write) w id A) :
    ∃ v, v.Sublist w ∧ Run (Active LinearWrite) v id A :=
  ((same_schedule A w).mp (h.weaken fun _ _ hf => hf.1)).trim

/-- GL is fast in the symmetric group. The two instruction sets allow
precisely the same length budgets for each invertible linear target. -/
theorem fast (A : Auto ι K) (budget : ℕ) :
    (∃ w : List ι, w.length ≤ budget ∧ Run (Active Write) w id A) ↔
    (∃ w : List ι, w.length ≤ budget ∧ Run (Active LinearWrite) w id A) := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨v, hv, hrun⟩ := subprogram A w h
    exact ⟨v, hv.length_le.trans hw, hrun⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, h.weaken fun _ _ hf => ⟨hf.1.1, hf.2⟩⟩

section Arbitrary
variable {α : Type}

/-- All functions updating at most the specified register. No bijection assumed. -/
def Update (i : ι) (F : State ι α → State ι α) : Prop :=
  ∀ x j, j ≠ i → F x j = x j

omit [Finite ι] in
lemma Run.initial_injective {S : Type} {P : ι → (S → S) → Prop} {w : List ι}
    {T A : S → S} (h : Run P w T A) (ha : Function.Injective A) :
    Function.Injective T := by
  induction w generalizing T with
  | nil => rw [Run] at h; exact h.symm ▸ ha
  | cons i w ih =>
    rw [Run] at h
    obtain ⟨F, _, hrun⟩ := h
    exact fun _ _ he => ih hrun (congrArg F he)

/-- On a finite state space, an injective target forces each step to be
a permutation when the initial map covers the state space. -/
lemma permutations [Finite α] {T A : State ι α → State ι α} {w : List ι}
    (h : Run Update w T A) (ht : Function.Surjective T) (ha : Function.Injective A) :
    Run Write w T A := by
  induction w generalizing T with
  | nil => exact h
  | cons i w ih =>
    rw [Run] at h ⊢
    obtain ⟨F, hf, hr⟩ := h
    have inj : Function.Injective F := by
      intro x y he
      obtain ⟨a, rfl⟩ := ht x
      obtain ⟨b, rfl⟩ := ht y
      exact congrArg T (hr.initial_injective ha he)
    have onto := Finite.surjective_of_injective inj
    exact ⟨F, ⟨⟨inj, onto⟩, hf⟩, ih hr (onto.comp ht)⟩

theorem arbitrary_schedule [Finite K] (A : Auto ι K) (w : List ι) :
    Run Update w id A ↔ Run LinearWrite w id A := by
  constructor
  · intro h
    exact (same_schedule A w).mp (permutations h Function.surjective_id A.injective)
  · exact fun h => h.weaken fun _ _ hf => hf.1.2

end Arbitrary

section Checks

/-- A three-write palindrome suffices for every invertible two-register target. -/
theorem three_writes (A : Auto Bool K) :
    Run LinearWrite [false, true, false] id A := by
  apply sufficient (LinearEquiv.refl K (State Bool K)) A
  intro p s he y
  have cover : (∀ j : Bool, j ∈ p) ∨ (∀ j : Bool, j ∈ s) := by
    cases p with
    | nil =>
      simp only [List.nil_append] at he
      subst s
      right
      intro j
      cases j <;> simp
    | cons a p =>
      obtain ⟨rfl, he'⟩ := List.cons.inj he
      change p ++ s = [true, false] at he'
      cases p with
      | nil =>
        simp only [List.nil_append] at he'
        rw [he']
        right
        intro j
        cases j <;> simp
      | cons b p =>
        obtain ⟨rfl, _⟩ := List.cons.inj he'
        left
        intro j
        cases j <;> simp
  rcases cover with hp | hs
  · exact ⟨A.symm y, fun j hj => (hj (hp j)).elim, fun j _ => congrFun (A.apply_symm_apply y) j⟩
  · exact ⟨y, fun _ _ => rfl, fun j hj => (hj (hs j)).elim⟩

/-- The first completed output cannot be the untouched second input. -/
theorem two_writes_fail (A : Auto Bool K) (h : ∀ x, A x false = x true) :
    ¬ Run Write [false, true] id A := by
  intro hr
  let y : State Bool K := fun b => if b then 0 else 1
  obtain ⟨x, hu, hv⟩ := necessary hr Function.surjective_id [false] [true] rfl y
  have h₀ : x true = 0 := hu true (by simp)
  have h₁ : A x false = 1 := hv false (by simp)
  exact zero_ne_one (h₀.symm.trans ((h x).symm.trans h₁))

end Checks
end RegisterFast

#print axioms RegisterFast.fast
#print axioms RegisterFast.subprogram
#print axioms RegisterFast.same_schedule
#print axioms RegisterFast.arbitrary_schedule
#print axioms RegisterFast.permutations
#print axioms RegisterFast.three_writes
#print axioms RegisterFast.two_writes_fail
