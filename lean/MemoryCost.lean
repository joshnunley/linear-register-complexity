import Memory

/-! The whole tradeoff. If k is the excess and a is the unavoidable
initial demand, adding s scratch scalars replaces k by max(a,k-s).
This holds even when some displacements are unwritable. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}
variable {Z : Type} [AddCommGroup Z] [Module K Z]
variable [FiniteDimensional K W] [FiniteDimensional K Z]

def initialLoss (w : Word K W) (T A : V →ₗ[K] W) :=
  finrank K (demand T A ⊥ (space w))

lemma initial_size (U : Submodule K Z) (w : Word K W) (T A : V →ₗ[K] W) :
    initialLoss (memory U w) (pad Z T) (pad Z A) = initialLoss w T A := by
  have hz : (⊥ : Submodule K (W × Z)) =
      (⊥ : Submodule K W).prod (⊥ : Submodule K Z) := prod_bot.symm
  unfold initialLoss
  rw [total,hz,demand_pad,size_prod,finrank_bot,add_zero]

lemma cross (Z : Type) [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (X Y : Submodule K W) (T A : V →ₗ[K] W) (r : ℕ) :
    (finrank K (demand (pad Z T) (pad Z A) (X.prod ⊤) (Y.prod ⊤)) ≤
      finrank K ((X.prod ⊤ ⊓ Y.prod ⊤) : Submodule K (W × Z)) + r) ↔
    finrank K (demand T A X Y) ≤ finrank K (X ⊓ Y : Submodule K W) + (finrank K Z + r) := by
  rw [demand_pad,prod_inf_prod,inf_idem,size_prod,size_prod,finrank_bot,finrank_top,add_zero,add_assoc]

theorem memory_bound (U : Submodule K Z) (w : Word K W) (T A : V →ₗ[K] W) (r : ℕ) :
    bound (memory U w) (pad Z T) (pad Z A) r ↔
      initialLoss w T A ≤ r ∧ bound w T A (finrank K Z + r) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rw [← initial_size U,initialLoss]
      have he := h [] _ rfl
      rw [space_nil,bot_inf_eq,finrank_bot,zero_add] at he
      exact he
    · rintro p s rfl
      apply (cross Z _ _ T A r).mp
      have he := h (port K W Z :: middle U p) (middle U s ++ [port K W Z])
          (by simp [memory,middle])
      rw [space_cons, port_join,after] at he
      exact he
  · rintro ⟨h₀,h₁⟩ p s he
    rcases memory_cut U he with rfl|rfl|⟨a,b,hw,hp,hs⟩
    · rw [List.nil_append] at he
      rw [he,space_nil,bot_inf_eq,finrank_bot,zero_add,← initialLoss,initial_size]
      exact h₀
    · rw [space_nil,demand,inf_bot_eq,finrank_bot]
      exact Nat.zero_le _
    · rw [hp,hs,cross]
      exact h₁ a b hw

theorem memory_excess (U : Submodule K Z) (w : Word K W) (T A : V →ₗ[K] W) :
    excess (memory U w) (pad Z T) (pad Z A) =
      max (initialLoss w T A) (excess w T A - finrank K Z) := by
  have hi := (memory_bound U w T A _).mp (worst _ _ _)
  have hl := least hi.2
  apply le_antisymm
  · apply least
    apply (memory_bound U w T A _).mpr
    refine ⟨le_max_left _ _,fun p s he => ?_⟩
    exact (worst w T A p s he).trans (Nat.add_le_add_left (by omega) _)
  · exact max_le hi.1 (by omega)

theorem memory_loss [FiniteDimensional K V]
    (U : Submodule K Z) (w : Word K W) (T A : V →ₗ[K] W) :
    distance (memory U w) (pad Z T) (pad Z A) =
      finrank K V - finrank K (valid w T A) +
        max (initialLoss w T A) (excess w T A - finrank K Z) := by
  rw [distance,memory_valid,memory_excess]

end Schedule
#print axioms Schedule.memory_bound
#print axioms Schedule.memory_loss
