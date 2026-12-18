import CutPacking

/-! Over a finite field, the best possible number of successes, even
with arbitrary functions, is a power of the field size. Its exponent
is precisely the dimension of the optimal linear agreement space. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

variable [Finite K]

theorem card_space (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [FiniteDimensional K V] :
    Nat.card V = Nat.card K ^ finrank K V := by
  let := Fintype.ofFinite K
  let : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using Module.card_fintype (finBasis K V)

variable [FiniteDimensional K W] [FiniteDimensional K V]

theorem success_bound (T A : V →ₗ[K] W) {P : W → W} (h : program w P) :
    Nat.card (correct T A P) ≤ Nat.card K ^ (finrank K V - distance w T A) := by
  obtain ⟨p,s,rfl,he⟩ := critical w T A
  obtain ⟨e,hinj⟩ := pack p s T A h
  let : Finite V := Module.finite_of_finite K
  let : Finite W := Module.finite_of_finite K
  have hc := Nat.card_le_card_of_injective e hinj
  rw [Nat.card_prod,Nat.card_prod, card_space K (demand _ _ _ _),
      card_space K (valid _ _ _), card_space K (space p ⊓ space s : Submodule K W),
      ← pow_add,he] at hc
  have ht := size_formula (p ++ s) T A
  rw [← ht, add_assoc, add_comm (excess _ _ _), pow_add _ (finrank K V - distance _ _ _)] at hc
  exact Nat.le_of_mul_le_mul_right hc (pow_pos Nat.card_pos _)

omit [FiniteDimensional K W] in
theorem count_linear (T A : V →ₗ[K] W) (F : W →ₗ[K] W) :
    Nat.card (correct T A F) = Nat.card K ^ (finrank K V - finrank K (A - F.comp T).range) := by
  have he : Nat.card (correct T A F) = Nat.card (A - F.comp T).ker := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun x => ?_)
    change F (T x) = A x ↔ A x - F (T x) = 0
    rw [sub_eq_zero,eq_comm]
  have hr := (A - F.comp T).finrank_range_add_finrank_ker
  rw [he,card_space K (A - F.comp T).ker]
  congr 1
  omega

theorem best_success (w : Word K W) (T A : V →ₗ[K] W) :
    IsGreatest {n | ∃ P, program w P ∧ Nat.card (correct T A P) = n}
      (Nat.card K ^ (finrank K V - distance w T A)) := by
  obtain ⟨F,hF,he⟩ := (best_rank w T A).1
  refine ⟨⟨F,forget hF,by rw [count_linear,he]⟩,?_⟩
  rintro _ ⟨P,hP,rfl⟩
  exact success_bound T A hP

theorem arbitrary_exact (w : Word K W) (T A : V →ₗ[K] W) :
    (∃ P, program w P ∧ ∀ x, P (T x) = A x) ↔ realizes w T A := by
  constructor
  · rintro ⟨P,hP,h⟩
    let : Finite V := Module.finite_of_finite K
    let : Finite (correct T A P) := by unfold correct; infer_instance
    have hv : Nat.card V ≤ Nat.card (correct T A P) :=
      Nat.card_le_card_of_injective (fun x => (⟨x,h x⟩ : correct T A P))
        (fun _ _ e => congrArg Subtype.val e)
    have hn := hv.trans (success_bound T A hP)
    obtain ⟨F,hF,he⟩ := (best_rank w T A).1
    rw [card_space K V,← he] at hn
    have h₂ : 1 < Nat.card K := by
      let := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hk := (Nat.pow_le_pow_iff_right h₂).mp hn
    have hr := (A - F.comp T).finrank_range_add_finrank_ker
    have hz : finrank K (A - F.comp T).range = 0 := by omega
    rw [Submodule.finrank_eq_zero,LinearMap.range_eq_bot,sub_eq_zero] at hz
    exact ⟨F,hF,hz.symm⟩
  · rintro ⟨F,hF,rfl⟩
    exact ⟨F,forget hF,fun _ => rfl⟩

end Schedule
#print axioms Schedule.best_success
#print axioms Schedule.arbitrary_exact
