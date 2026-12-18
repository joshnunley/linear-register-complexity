import Agreement

/-! Compress the outputs by one linear map injective on every demand
space. The optimal number of measurements is the largest demand
dimension, without subtracting any writable intersection. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

open scoped Classical
variable [FiniteDimensional K W]

def fitsIn (w : Word K W) (T A : V →ₗ[K] W) (k : ℕ) :=
  ∀ p s, p ++ s = w → finrank K (demand T A (space p) (space s)) ≤ k

lemma exists_peak (w : Word K W) (T A : V →ₗ[K] W) : ∃ k, fitsIn w T A k :=
  ⟨finrank K W,fun _ _ _ => Submodule.finrank_le _⟩

def peak (w : Word K W) (T A : V →ₗ[K] W) := Nat.find (exists_peak w T A)

theorem peak_cut (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ p s, p ++ s = w ∧ finrank K (demand T A (space p) (space s)) = peak w T A := by
  have h : fitsIn w T A (peak w T A) := Nat.find_spec _
  by_cases hz : peak w T A = 0
  · exact ⟨[],w,rfl,le_antisymm (h [] w rfl) (by omega)⟩
  have hn : ¬fitsIn w T A (peak w T A - 1) :=
    Nat.find_min (exists_peak w T A) (by change _ < peak w T A; omega)
  unfold fitsIn at hn
  push Not at hn
  obtain ⟨p,s,he,hh⟩ := hn
  exact ⟨p,s,he,le_antisymm (h p s he) (by omega)⟩

omit [FiniteDimensional K W] in
lemma cut_kernel (L : Submodule K W) :
    demand (T.comp (L.comap A).subtype) (A.comp (L.comap A).subtype) X Y =
      demand T A X Y ⊓ L := by
  rw [restricted,← image_hidden,map_inf_eq_map_inf_comap]

def separated (w : Word K W) (T A : V →ₗ[K] W) (L : Submodule K W) :=
  ∀ p s, p ++ s = w → demand T A (space p) (space s) ⊓ L = ⊥

lemma split_more (L : Submodule K W) (k : ℕ)
    (h : ∀ p s, p ++ s = w → finrank K (demand T A (space p) (space s) ⊓ L :
      Submodule K W) ≤ k) :
    ∃ M : Submodule K W, M ≤ L ∧ finrank K L ≤ finrank K M + k ∧ separated w T A M := by
  induction k generalizing L with
  | zero =>
    refine ⟨L,le_rfl,le_rfl,?_⟩
    intro p s he
    exact finrank_eq_zero.mp (Nat.le_zero.mp (h p s he))
  | succ k ih =>
    obtain ⟨g,hg⟩ := two_flags w (T.comp (L.comap A).subtype) (A.comp (L.comap A).subtype) ⊥
    simp only [bot_sup_eq,cut_kernel] at hg
    let N := L ⊓ g.ker
    have hr := rank_on g L
    have hl := (L.map g).finrank_le
    rw [finrank_self] at hl
    have hn : finrank K L ≤ finrank K N + 1 := by unfold N; omega
    have ht (p s : Word K W) (he : p ++ s = w) :
        finrank K (demand T A (space p) (space s) ⊓ N : Submodule K W) ≤ k := by
      let H := demand T A (space p) (space s)
      have hi : H ⊓ N ≤ H ⊓ L := inf_le_inf_left _ inf_le_left
      by_cases hz : H ⊓ L = ⊥
      · have hh := finrank_mono hi
        rw [hz,finrank_bot] at hh
        exact hh.trans (Nat.zero_le _)
      have hk : H ⊓ N ≤ g.ker := le_trans inf_le_right inf_le_right
      exact Nat.le_of_lt_succ ((strict_drop (hg p s he) hi hk hz).trans_le (h p s he))
    obtain ⟨M,hm,h₁,h₂⟩ := ih N ht
    exact ⟨M,hm.trans inf_le_left,by omega,h₂⟩

theorem common (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ L : Submodule K W, separated w T A L ∧ finrank K (W ⧸ L) = peak w T A := by
  have hh : fitsIn w T A (peak w T A) := Nat.find_spec _
  obtain ⟨L,_,hl,hs⟩ := split_more (w := w) (T := T) (A := A) ⊤ (peak w T A)
    (fun p s he => (finrank_mono inf_le_left).trans (hh p s he))
  obtain ⟨p,s,he,ht⟩ := peak_cut w T A
  have hd := (demand T A (space p) (space s)).finrank_sup_add_finrank_inf_eq L
  have hb := (demand T A (space p) (space s) ⊔ L : Submodule K W).finrank_le
  rw [hs p s he,finrank_bot] at hd
  rw [finrank_top] at hl
  have hr := L.finrank_quotient_add_finrank
  exact ⟨L,hs,by omega⟩

end Schedule
#print axioms Schedule.common
