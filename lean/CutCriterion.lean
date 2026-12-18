import Simultaneous

/-! Construct a linear program from just the image and cut tests.
Outer induction on word length. For a simultaneous first slot, inner
induction on its dimension sandwiches a smaller slot between two lines. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable {w : Word K W} {T A : V →ₗ[K] W} {u : W}

def ready (A : V →ₗ[K] W) (w : Word K W) :=
  ∀ T, fits w T A → realizes w T A

lemma ready.zero (hw : ready A w) : ready A (⊥::w) := by
  intro T h
  have ht : fits w T A := by
    refine ⟨?_,fun p s he => ?_⟩
    · simpa using h.1
    · have hh := h.2 (⊥::p) s (congrArg (⊥ :: ·) he)
      simpa using hh
  obtain ⟨F,hF,ha⟩ := hw T ht
  exact ⟨_,⟨LinearMap.id,F,by intro x; simp,hF,rfl⟩,ha⟩

variable [FiniteDimensional K W]

lemma ready.line (hw : ready A w) (hu : u ≠ 0) : ready A ((K ∙ u)::w) := by
  intro T h
  obtain ⟨f,hf⟩ := peel hu h
  obtain ⟨F,hF,ha⟩ := hw _ hf
  exact ⟨_,⟨_,F,allowed u f,hF,rfl⟩,ha⟩

lemma ready.prepend (U : Submodule K W) (hw : ready A w) : ready A (U::w) := by
  generalize hn : finrank K U = n
  induction n using Nat.strong_induction_on generalizing U w with
  | h n ih =>
    by_cases hu : U = ⊥
    · subst U; exact hw.zero
    obtain ⟨u,M,h₁,h₂,he⟩ := split_line hu
    have ht := ih (finrank K M) (hn ▸ finrank_lt_finrank_of_lt h₂) M (hw.line h₁) rfl
    intro T h
    exact bundle he (ht.line h₁ T (refine_slot he h))

theorem sufficient (h : fits w T A) : realizes w T A := by
  suffices ready A w from this T h
  clear h
  induction w with
  | nil =>
    intro T h
    refine ⟨LinearMap.id,rfl,?_⟩
    ext x
    exact (sub_eq_zero.mp (show A x - T x = 0 by simpa using h.1 x)).symm
  | cons U w ih => exact ih.prepend U

theorem cut_criterion (w : Word K W) (T A : V →ₗ[K] W) :
    realizes w T A ↔ fits w T A := ⟨necessary,sufficient⟩

end Schedule
#print axioms Schedule.sufficient
#print axioms Schedule.cut_criterion
