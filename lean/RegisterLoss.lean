import CutCriterion

/-! The displacement outside the writable space and the largest excess
of demand over capacity are two different contributions to rank loss. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

open scoped Classical
variable [FiniteDimensional K W] [FiniteDimensional K V]
    {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

def valid (w : Word K W) (T A : V →ₗ[K] W) := (space w).comap (A - T)
def hidden (T A : V →ₗ[K] W) (X Y : Submodule K W) := X.comap T ⊓ Y.comap A

def bound (w : Word K W) (T A : V →ₗ[K] W) (k : ℕ) :=
  ∀ p s, p ++ s = w → finrank K (demand T A (space p) (space s)) ≤
    finrank K (space p ⊓ space s : Submodule K W) + k

omit [FiniteDimensional K V] in
lemma exists_bound (w : Word K W) (T A : V →ₗ[K] W) : ∃ k, bound w T A k :=
  ⟨finrank K W,fun _ _ _ => (Submodule.finrank_le _).trans (Nat.le_add_left _ _)⟩

def excess (w : Word K W) (T A : V →ₗ[K] W) := Nat.find (exists_bound w T A)

def distance (w : Word K W) (T A : V →ₗ[K] W) :=
  finrank K V - finrank K (valid w T A) + excess w T A

omit [FiniteDimensional K V] in
lemma worst (w : Word K W) (T A : V →ₗ[K] W) : bound w T A (excess w T A) :=
  Nat.find_spec (exists_bound w T A)

omit [FiniteDimensional K V] in
lemma least {k : ℕ} (h : bound w T A k) : excess w T A ≤ k :=
  Nat.find_min' (exists_bound w T A) h

omit [FiniteDimensional K V] in
lemma critical (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ p s, p ++ s = w ∧ finrank K (demand T A (space p) (space s)) =
      finrank K (space p ⊓ space s : Submodule K W) + excess w T A := by
  by_cases h : excess w T A = 0
  · refine ⟨w,[],List.append_nil _,?_⟩
    rw [h,add_zero,space_nil,demand,inf_bot_eq,inf_bot_eq]
  have hn : ¬bound w T A (excess w T A - 1) := fun hb => by
    have := least hb
    omega
  unfold bound at hn
  push Not at hn
  obtain ⟨p,s,he,ht⟩ := hn
  have hl := worst w T A p s he
  exact ⟨p,s,he,by omega⟩

omit [FiniteDimensional K W] [FiniteDimensional K V] in
lemma image_hidden (T A : V →ₗ[K] W) (X Y : Submodule K W) :
    (hidden T A X Y).map A = demand T A X Y :=
  Submodule.map_inf_eq_map_inf_comap.symm

omit [FiniteDimensional K W] [FiniteDimensional K V] in
lemma hidden_le (T A : V →ₗ[K] W) (p s : Word K W) :
    hidden T A (space p) (space s) ≤ valid (p ++ s) T A := by
  rintro x ⟨hx,hy⟩
  change A x - T x ∈ space (p ++ s)
  rw [join,sub_eq_neg_add]
  exact mem_sup.mpr ⟨_,(space p).neg_mem (show T x ∈ space p from hx),A x,hy,rfl⟩

omit [FiniteDimensional K W] in
theorem rank_on {Z : Type} [AddCommGroup Z] [Module K Z] (F : V →ₗ[K] Z)
    (L : Submodule K V) :
    finrank K (L.map F) + finrank K (L ⊓ F.ker : Submodule K V) = finrank K L := by
  have h := (F.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← L.finrank_map_subtype_eq, map_comap_eq, range_subtype] at h
  exact h

omit [FiniteDimensional K W] in
lemma image_growth (A : V →ₗ[K] W) (h : L ≤ M) :
    finrank K (M.map A) + finrank K L ≤ finrank K (L.map A) + finrank K M := by
  have h₁ := rank_on A M
  have h₂ := rank_on A L
  have h₃ := finrank_mono (inf_le_inf_right A.ker h)
  omega

end Schedule
#print axioms Schedule.critical
#print axioms Schedule.rank_on
