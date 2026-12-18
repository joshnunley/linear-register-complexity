import Confusion

/-! Exact clique, coloring and independent set numbers against
arbitrary competing sets and colorings. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

variable {C I : Set V}

lemma missing_edges (hc : clique w T A C) (hi : stable w T A I) :
    Function.Injective (fun z : C × I => z.1.val + z.2.val) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  change x.val + y.val = a.val + b.val at h
  have he : x.val = a.val := by
    by_contra hn
    have hh := hc _ x.property _ a.property hn
    have ht : x.val - a.val = b.val - y.val := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      exact h.trans (add_comm _ _)
    rw [ht] at hh
    exact hi _ b.property _ y.property hh
  rw [he] at h
  exact Prod.ext (Subtype.ext he) (Subtype.ext (add_left_cancel h))

lemma coloring_lower {D : Type} [Finite D] {c : V → D}
    (hc : clique w T A C) (hd : colors w T A c) :
    Nat.card C ≤ Nat.card D := by
  refine Nat.card_le_card_of_injective (fun x : C => c x.val) ?_
  intro x y h
  by_contra hn
  exact hd _ _ (hc _ x.property _ y.property (mt Subtype.ext hn)) h

theorem graph_counts [Finite K] [FiniteDimensional K W] [FiniteDimensional K V]
    (w : Word K W) (T A : V →ₗ[K] W) :
    IsGreatest {n | ∃ C : Set V, clique w T A C ∧ Nat.card C = n}
      (Nat.card K ^ peak w T A) ∧
    IsLeast {n | ∃ (D : Type) (_ : Finite D) (f : V → D), colors w T A f ∧ Nat.card D = n}
      (Nat.card K ^ peak w T A) ∧
    IsGreatest {n | ∃ I : Set V, stable w T A I ∧ Nat.card I = n}
      (Nat.card K ^ (finrank K V - peak w T A)) := by
  obtain ⟨C,I,L,hc,hi,hl,hc',hi',hd⟩ := graph_spaces w T A
  let : Finite V := Module.finite_of_finite K
  let : Finite (W ⧸ L) := Module.finite_of_finite K
  have ec : Nat.card C = Nat.card K ^ peak w T A := by rw [card_space K C,hc]
  have el : Nat.card (W ⧸ L) = Nat.card K ^ peak w T A := by rw [card_space K (W ⧸ L),hl]
  have ei : Nat.card I = Nat.card K ^ (finrank K V - peak w T A) := by
    rw [card_space K I]
    congr 1
    omega
  refine ⟨⟨⟨C,hc',ec⟩,?_⟩,⟨⟨W ⧸ L,inferInstance,_,hd,el⟩,?_⟩,⟨⟨I,hi',ei⟩,?_⟩⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact (coloring_lower hD hd).trans_eq el
  · rintro _ ⟨D,hD,f,hf,rfl⟩
    exact ec.symm.trans_le (coloring_lower hc' hf)
  · rintro _ ⟨J,hJ,rfl⟩
    have hb := Nat.card_le_card_of_injective _ (missing_edges hc' hJ)
    rw [Nat.card_prod,card_space K V] at hb
    change Nat.card C * Nat.card J ≤ _ at hb
    rw [ec] at hb
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.card_pos (α := K)) (peak w T A))
    rw [← pow_add,show peak w T A + (finrank K V - peak w T A) = finrank K V by omega]
    exact hb

end Schedule
#print axioms Schedule.graph_counts
