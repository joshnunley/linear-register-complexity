import CosetPrograms

/-! Exact optimal success for arbitrary finite auxiliary alphabets.
Every extra symbol buys the same number of successful inputs, up to
the cap imposed by the initial cut and unwritable displacement. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}
variable {S : Type} {P : W → W} [Finite S] [Finite K]
    [FiniteDimensional K W] [FiniteDimensional K V]
variable [Nonempty S]

lemma embed_symbols {n : ℕ} {D : Type} [Finite D] (h : n ≤ Nat.card D) :
    Nonempty (Fin n ↪ D) := by
  let := Fintype.ofFinite D
  apply Function.Embedding.nonempty_of_card_le
  simpa [Nat.card_eq_fintype_card] using h

theorem alphabet_attained (S : Type) [Finite S] [Nonempty S] (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ P, fixed S w P ∧ Nat.card (correct T A P) = bestCount S w T A := by
  obtain ⟨F,hF,he⟩ := (best_rank w T A).1
  let L := (A - F.comp T).ker
  obtain ⟨M,hm,hi,hs⟩ := complement_size hF (show L = _ from rfl) he
  let : Finite V := Module.finite_of_finite K
  let n := min (Nat.card S) (Nat.card M)
  obtain ⟨t⟩ := embed_symbols (show n ≤ Nat.card M from min_le_right _ _)
  obtain ⟨enc⟩ := embed_symbols (show n ≤ Nat.card S from min_le_left _ _)
  obtain ⟨P,hP,e,hinj⟩ := translated hF (show L = _ from rfl) hm hi t enc
  refine ⟨P,hP,le_antisymm (dynamic_bound T A (fixed_dynamic hP)) ?_⟩
  let : Finite (correct T A P) := by unfold correct; infer_instance
  have hle := Nat.card_le_card_of_injective e hinj
  have hr : finrank K L = finrank K V - distance w T A := by
    have := (A - F.comp T).finrank_range_add_finrank_ker
    unfold L
    omega
  rw [Nat.card_prod,Nat.card_fin,card_space K L,hr] at hle
  unfold n at hle
  rw [card_space K M,hs] at hle
  exact hle

theorem alphabet_law (S : Type) [Finite S] [Nonempty S] (w : Word K W) (T A : V →ₗ[K] W) :
    IsGreatest {n | ∃ P, fixed S w P ∧ Nat.card (correct T A P) = n} (bestCount S w T A) ∧
    IsGreatest {n | ∃ P, dynamic S w P ∧ Nat.card (correct T A P) = n} (bestCount S w T A) := by
  obtain ⟨P,hP,hc⟩ := alphabet_attained S w T A
  refine ⟨⟨⟨P,hP,hc⟩,?_⟩,⟨⟨P,fixed_dynamic hP,hc⟩,?_⟩⟩
  · rintro _ ⟨G,hG,rfl⟩
    exact dynamic_bound _ _ (fixed_dynamic hG)
  · rintro _ ⟨G,hG,rfl⟩
    exact dynamic_bound _ _ hG

end Schedule
#print axioms Schedule.alphabet_attained
#print axioms Schedule.alphabet_law
