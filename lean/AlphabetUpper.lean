import Alphabet
import Mathlib.Data.Finite.Sigma

/-! Collapse a schedule to the two slots on either side of a worst
cut. At this cut the memory state selects a suffix. Counting over all
states bounds the gain. At the initial cut there is no gain. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}
variable {S : Type} {P : W → W} [Finite S] [Finite K]
    [FiniteDimensional K W] [FiniteDimensional K V]

lemma fixed_sum (T A : V →ₗ[K] W) (h : fixed S w P) :
    Nat.card (correct T A P) ≤ Nat.card S * Nat.card K ^ (finrank K V - distance w T A) := by
  obtain ⟨a,f,hf,he⟩ := h
  let := Fintype.ofFinite S
  let : Finite V := Module.finite_of_finite K
  let : ∀ i, Finite (correct T A (f i)) := fun i => by unfold correct; infer_instance
  let enc : correct T A P → Σ i : S, correct T A (f i) :=
    fun z => ⟨a (T z.val),z.val,(he _).symm.trans z.property⟩
  have hinj : Function.Injective enc := fun _ _ e =>
    Subtype.ext (congrArg (fun x => x.snd.val) e)
  have hc := Nat.card_le_card_of_injective enc hinj
  rw [Nat.card_sigma] at hc
  refine hc.trans ?_
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => success_bound T A (hf i))

omit [Finite K] [FiniteDimensional K V] in
lemma initial_le (w : Word K W) (T A : V →ₗ[K] W) :
    initialLoss w T A ≤ excess w T A := by
  have h := worst w T A [] w rfl
  rw [space_nil,bot_inf_eq,finrank_bot,zero_add] at h
  exact h

omit [Finite K] [FiniteDimensional K V] in
lemma coarsen (T A : V →ₗ[K] W) :
    ∃ p s, p ++ s = w ∧ distance w T A ≤ distance [space p,space s] T A := by
  obtain ⟨p,s,rfl,he⟩ := critical w T A
  refine ⟨p,s,rfl,?_⟩
  have ht := worst [space p,space s] T A [space p] [space s] rfl
  rw [space_cons,space_cons,space_nil,sup_bot_eq,sup_bot_eq] at ht
  have hx : excess (p ++ s) T A ≤ excess [space p,space s] T A := by omega
  unfold distance valid
  rw [join,space_cons,space_cons,space_nil,sup_bot_eq]
  exact Nat.add_le_add_left hx _

def bestCount (S : Type) (w : Word K W) (T A : V →ₗ[K] W) :=
  min (Nat.card S) (Nat.card K ^ (excess w T A - initialLoss w T A)) *
    Nat.card K ^ (finrank K V - distance w T A)

theorem dynamic_bound (T A : V →ₗ[K] W) (h : dynamic S w P) :
    Nat.card (correct T A P) ≤ bestCount S w T A := by
  unfold bestCount
  rw [min_mul]
  apply le_min
  · obtain ⟨p,s,rfl,hc⟩ := coarsen (w := w) T A
    apply (fixed_sum T A (dynamic_two p s h)).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le_sub_left hc _))
  · apply (success_bound T A (dynamic_one h)).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right Nat.card_pos
    have hv := size_formula [space w] T A
    have hi := initial_le [space w] T A
    rw [valid,space_cons,space_nil,sup_bot_eq] at hv
    rw [initialLoss,space_cons,space_nil,sup_bot_eq] at hi
    have h₁ := size_formula w T A
    unfold valid at h₁
    unfold initialLoss
    omega

end Schedule
#print axioms Schedule.coarsen
#print axioms Schedule.dynamic_bound
