import RegisterLoss

/-! A subspace of inputs of the optimal codimension. Once the
displacement is writable, a suitable hyperplane restriction decreases
all positive deficits at the same time. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

lemma restricted (T A : V →ₗ[K] W) (X Y : Submodule K W) (L : Submodule K V) :
    demand (T.comp L.subtype) (A.comp L.subtype) X Y =
      (hidden T A X Y ⊓ L : Submodule K V).map A := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x.val,⟨⟨hx,hy⟩,x.property⟩,rfl⟩
  · rintro _ ⟨x,⟨⟨hx,hy⟩,hz⟩,rfl⟩
    exact ⟨⟨⟨x,hz⟩,hx,rfl⟩,hy⟩

lemma restrict_bound [FiniteDimensional K W] {k : ℕ} (h : bound w T A k) (L : Submodule K V) :
    bound w (T.comp L.subtype) (A.comp L.subtype) k := by
  intro p s he
  rw [restricted]
  have hh := h p s he
  rw [← image_hidden] at hh
  exact (finrank_mono (map_mono inf_le_left)).trans hh

variable [FiniteDimensional K W] [FiniteDimensional K V]

theorem one_level {k : ℕ} (h : bound w (T.comp L.subtype) (A.comp L.subtype) (k+1)) :
    ∃ M : Submodule K V, M ≤ L ∧ finrank K L ≤ finrank K M + 1 ∧
      bound w (T.comp M.subtype) (A.comp M.subtype) k := by
  obtain ⟨g,hg⟩ := two_flags w (T.comp L.subtype) (A.comp L.subtype) ⊥
  simp only [bot_sup_eq,restricted] at hg
  let M := L ⊓ (g.comp A).ker
  refine ⟨M,inf_le_left,?_,?_⟩
  · have h₁ := rank_on (g.comp A) L
    have h₂ := (L.map (g.comp A)).finrank_le
    rw [finrank_self] at h₂
    unfold M
    omega
  · intro p s he
    rw [restricted]
    have ht := h p s he
    rw [restricted] at ht
    let C := hidden T A (space p) (space s)
    have hle : (C ⊓ M : Submodule K V).map A ≤ (C ⊓ L : Submodule K V).map A :=
      map_mono (inf_le_inf_left _ inf_le_left)
    have hk : (C ⊓ M : Submodule K V).map A ≤ g.ker := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2.2
    by_cases hz : (C ⊓ L : Submodule K V).map A = ⊥
    · have hh := finrank_mono hle
      rw [hz,finrank_bot] at hh
      exact hh.trans (Nat.zero_le _)
    exact Nat.le_of_lt_succ ((strict_drop (hg p s he) hle hk hz).trans_le ht)

theorem agree_on {k : ℕ} (hl : L ≤ valid w T A)
    (h : bound w (T.comp L.subtype) (A.comp L.subtype) k) :
    ∃ F, linear w F ∧ finrank K L ≤ finrank K (A - F.comp T).ker + k := by
  induction k generalizing L with
  | zero =>
    have hc : fits w (T.comp L.subtype) (A.comp L.subtype) :=
      ⟨fun x => hl x.property,fun p s he => h p s he⟩
    obtain ⟨F,hF,he⟩ := sufficient hc
    refine ⟨F,hF,finrank_mono ?_⟩
    intro x hx
    exact sub_eq_zero.mpr (LinearMap.congr_fun he ⟨x,hx⟩).symm
  | succ k ih =>
    obtain ⟨M,hm,h₁,h₂⟩ := one_level h
    obtain ⟨F,hF,h₃⟩ := ih (hm.trans hl) h₂
    exact ⟨F,hF,by omega⟩

theorem attainable (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ F, linear w F ∧ finrank K (A - F.comp T).range ≤ distance w T A := by
  obtain ⟨F,hF,he⟩ := agree_on le_rfl (restrict_bound (worst w T A) (valid w T A))
  refine ⟨F,hF,?_⟩
  have hr := (A - F.comp T).finrank_range_add_finrank_ker
  unfold distance
  omega

end Schedule
#print axioms Schedule.one_level
#print axioms Schedule.attainable
