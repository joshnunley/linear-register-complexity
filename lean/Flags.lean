import RegModel

/-! Two nested flags over an arbitrary field. For a vector x, the same
functional can kill every member of a flag that misses x. For the
intersections of opposite flags we hit every nontrivial member at once. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable {x : W} {X : Submodule K W}

lemma separate (h : x ∉ X) :
    ∃ f : W →ₗ[K] K, f x = 1 ∧ ∀ z ∈ X, f z = 0 := by
  obtain ⟨f,hf,he⟩ := LinearMap.exists_extend_of_notMem (0 : X →ₗ[K] K) h 1
  exact ⟨f,he,fun z hz => LinearMap.congr_fun hf ⟨z,hz⟩⟩

lemma prefixes (w : Word K W) (h : x ∉ X) :
    ∃ f : W →ₗ[K] K, f x = 1 ∧ (∀ z ∈ X, f z = 0) ∧
      ∀ p s, p ++ s = w → x ∉ X ⊔ space p → ∀ z ∈ X ⊔ space p, f z = 0 := by
  induction w generalizing X with
  | nil =>
    obtain ⟨f,hf,hx⟩ := separate h
    refine ⟨f,hf,hx,fun p s e => ?_⟩
    simp [(List.append_eq_nil_iff.mp e).1]
    exact fun _ => hx
  | cons U w ih =>
    by_cases hu : x ∈ X ⊔ U
    · obtain ⟨f,hf,hx⟩ := separate h
      refine ⟨f,hf,hx,?_⟩
      rintro (_ | ⟨v,p⟩) s he hn
      · simpa using hx
      obtain ⟨rfl,_⟩ := List.cons.inj he
      exact False.elim (hn ((sup_le_sup_left (le_sup_left : v ≤ v ⊔ space p) X) hu))
    obtain ⟨f,hf,hx,hp⟩ := ih hu
    have h₀ : ∀ z ∈ X, f z = 0 := fun z hz => hx _ ((le_sup_left : X ≤ X ⊔ U) hz)
    refine ⟨f,hf,h₀,?_⟩
    rintro (_ | ⟨v,p⟩) s he
    · intro _; simpa using h₀
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    simpa [sup_assoc] using hp p s he'

lemma rev_space (w : Word K W) : space w.reverse = space w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [join,ih,sup_comm]

lemma suffixes (w : Word K W) (h : x ≠ 0) :
    ∃ f : W →ₗ[K] K, f x = 1 ∧
      ∀ p s, p ++ s = w → x ∉ space s → ∀ z ∈ space s, f z = 0 := by
  obtain ⟨f,hf,_,hh⟩ := prefixes (x := x) (X := ⊥) w.reverse (by simp [h])
  refine ⟨f,hf,fun p s he => ?_⟩
  simpa [rev_space] using hh s.reverse p.reverse (by rw [← he,List.reverse_append])

def hits (D : Submodule K W) (f : W →ₗ[K] K) := D ≠ ⊥ → ∃ x ∈ D, f x ≠ 0

lemma first_cut (w : Word K W) (D : Submodule K W) (g : W →ₗ[K] K) :
    ∃ f : W →ₗ[K] K, hits (D ⊓ space w) f ∧
      ∀ p s, p ++ s = w → ∀ E, D ≤ E → hits (E ⊓ space s) g → hits (E ⊓ space s) f := by
  by_cases hh : hits (D ⊓ space w) g
  · exact ⟨g,hh,fun _ _ _ _ _ h => h⟩
  unfold hits at hh
  push Not at hh
  obtain ⟨hn,hg⟩ := hh
  obtain ⟨x,hx,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨e,he,hs⟩ := suffixes w hz
  have hv : (g + e) x ≠ 0 := by simp [hg x hx, he]
  refine ⟨g + e,fun _ => ⟨x,hx,hv⟩,?_⟩
  intro p s hp E hE h hne
  by_cases hu : x ∈ space s
  · exact ⟨x,⟨hE hx.1,hu⟩,hv⟩
  obtain ⟨y,hy,ht⟩ := h hne
  exact ⟨y,hy,by simp [hs p s hp hu y hy.2,ht]⟩

theorem two_flags (w : Word K W) (T A : V →ₗ[K] W) (X : Submodule K W) :
    ∃ f : W →ₗ[K] K, ∀ p s, p ++ s = w →
      hits (demand T A (X ⊔ space p) (space s)) f := by
  induction w generalizing X with
  | nil =>
    refine ⟨0,fun p s h => ?_⟩
    simp [hits,demand,(List.append_eq_nil_iff.mp h).2]
  | cons U w ih =>
    obtain ⟨g,hg⟩ := ih (X ⊔ U)
    obtain ⟨f,hf,ht⟩ := first_cut (U::w) ((X.comap T).map A) g
    refine ⟨f,?_⟩
    rintro (_ | ⟨v,p⟩) s he
    · change s = U :: w at he
      simpa [demand,he] using hf
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    apply ht (v::p) s he _ (map_mono (comap_mono le_sup_left))
    simpa [demand,sup_assoc] using hg p s he'

end Schedule
#print axioms Schedule.two_flags
