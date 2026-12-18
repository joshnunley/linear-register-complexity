import MemoryCost

/-! Optimal programs may always clear the memory. This includes inputs
where the computed ordinary output is wrong. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}
variable {Z : Type} [AddCommGroup Z] [Module K Z]
lemma post_last {F G : W →ₗ[K] W} (h : linear (w ++ [X]) F) (hg : legal X G) :
    linear (w ++ [X]) (G.comp F) := by
  induction w generalizing F with
  | nil =>
    rw [List.nil_append,linear] at h ⊢
    obtain ⟨f,g,hf,hg',rfl⟩ := h
    rw [linear] at hg'
    subst g
    refine ⟨G.comp f,LinearMap.id,?_,rfl,rfl⟩
    intro x
    simpa using X.add_mem (hg (f x)) (hf x)
  | cons U w ih =>
    rw [List.cons_append,linear] at h ⊢
    obtain ⟨f,g,hf,hg',rfl⟩ := h
    exact ⟨f,_,hf,ih hg',rfl⟩

def reset (K W Z : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z] :
    W × Z →ₗ[K] W × Z := (LinearMap.fst K W Z).prod 0

lemma clear_final (U : Submodule K Z) {F : W × Z →ₗ[K] W × Z}
    (h : linear (memory U w) F) :
    linear (memory U w) ((reset K W Z).comp F) := by
  have hl : legal (port K W Z) (reset K W Z) := by
    intro x
    exact ⟨show x.1 - x.1 ∈ (⊥ : Submodule K W) by simp,mem_top⟩
  exact post_last (w := port K W Z :: middle U w) h hl

variable [FiniteDimensional K W] [FiniteDimensional K V] [FiniteDimensional K Z]

def memoryCost (Z : Type) [AddCommGroup Z] [Module K Z] (w : Word K W) (T A : V →ₗ[K] W) :=
  finrank K V - finrank K (valid w T A) +
    max (initialLoss w T A) (excess w T A - finrank K Z)

theorem optimal_reset (w : Word K W) (T A : V →ₗ[K] W) (U : Submodule K Z) :
    ∃ F, linear (memory U w) F ∧ (∀ z, (F z).2 = 0) ∧
      finrank K (pad Z A - F.comp (pad Z T)).range = memoryCost Z w T A := by
  obtain ⟨F,hF,he⟩ := (best_rank (memory U w) (pad Z T) (pad Z A)).1
  let G := (reset K W Z).comp F
  have hl : linear (memory U w) G := clear_final U hF
  refine ⟨G,hl,fun _ => rfl,?_⟩
  have hh : (pad Z A - F.comp (pad Z T)).ker ≤ (pad Z A - G.comp (pad Z T)).ker := by
    intro x hx
    have ho : pad Z A x = F (pad Z T x) := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,LinearMap.comp_apply]
    change pad Z A x = reset K W Z (F (pad Z T x))
    rw [← ho]
    rfl
  rw [memoryCost,← memory_loss U]
  apply le_antisymm _ (loss_le hl _ _)
  rw [← he]
  have ht := finrank_mono hh
  have h₁ := (pad Z A - F.comp (pad Z T)).finrank_range_add_finrank_ker
  have h₂ := (pad Z A - G.comp (pad Z T)).finrank_range_add_finrank_ker
  omega

theorem success_tradeoff [Finite K] (w : Word K W) (T A : V →ₗ[K] W) (U : Submodule K Z) :
    IsGreatest {n | ∃ P, program (memory U w) P ∧
      Nat.card (correct (pad Z T) (pad Z A) P) = n}
        (Nat.card K ^ (finrank K V - memoryCost Z w T A)) ∧
    ∃ F, linear (memory U w) F ∧ (∀ z, (F z).2 = 0) ∧
      Nat.card (correct (pad Z T) (pad Z A) F) =
        Nat.card K ^ (finrank K V - memoryCost Z w T A) := by
  obtain ⟨F,hF,hc,he⟩ := optimal_reset w T A U
  refine ⟨?_,F,hF,hc,by rw [count_linear,he]⟩
  rw [memoryCost,← memory_loss U]
  exact best_success _ _ _

end Schedule
#print axioms Schedule.optimal_reset
#print axioms Schedule.success_tradeoff
