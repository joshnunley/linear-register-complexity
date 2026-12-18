import Flags

/-! The size of a cut is controlled by the dimension formula for two
subspaces. No cardinal argument is needed for linear instructions. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable {w : Word K W} {T A : V →ₗ[K] W} {X Y U H D : Submodule K W}

lemma factor (h : ∀ x, T x = 0 → A x = 0) :
    ∃ B : W →ₗ[K] W, ∀ x, B (T x) = A x := by
  have hp : Function.Surjective T.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨S,hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  obtain ⟨B,hB⟩ := (A.comp S).exists_extend
  refine ⟨B,fun x => ?_⟩
  have hz : T (S (T.rangeRestrict x)) = T x :=
    congrArg Subtype.val (LinearMap.congr_fun hS (T.rangeRestrict x))
  have ha := h (S (T.rangeRestrict x) - x) (by rw [map_sub,hz,sub_self])
  rw [map_sub,sub_eq_zero] at ha
  exact (LinearMap.congr_fun hB (T.rangeRestrict x)).trans ha

lemma necessary [FiniteDimensional K W] (h : realizes w T A) : fits w T A := by
  obtain ⟨F,hF,rfl⟩ := h
  refine ⟨fun x => moves (forget hF) (T x),?_⟩
  rintro p s rfl
  obtain ⟨f,g,hf,hg,rfl⟩ := linear_split p s hF
  have le : demand T ((g.comp f).comp T) (space p) (space s) ≤
      (space p ⊓ space s : Submodule K W).map g := by
    rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨f (T x),⟨?_,?_⟩,rfl⟩
    · simpa using (space p).add_mem (moves (forget hf) (T x)) (show T x ∈ space p from hx)
    · change g (f (T x)) ∈ space s at hy
      simpa using (space s).sub_mem hy (moves (forget hg) (f (T x)))
  exact (finrank_mono le).trans (finrank_map_le g _)

variable [FiniteDimensional K W]

lemma initial (h : fits w T A) (x : V) (hx : T x = 0) : A x = 0 := by
  have he := h.2 [] w rfl
  have hb : finrank K (demand T A ⊥ (space w)) ≤ finrank K (⊥ : Submodule K W) :=
    he.trans (finrank_mono inf_le_left)
  rw [finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at hb
  have ha : A x ∈ demand T A ⊥ (space w) :=
    ⟨⟨x,show T x ∈ (⊥ : Submodule K W) by simp [hx],rfl⟩,by simpa [hx] using h.1 x⟩
  rwa [hb,mem_bot] at ha

lemma grow_left (h : X ≤ U) :
    finrank K (U ⊓ Y : Submodule K W) + finrank K X ≤
      finrank K (X ⊓ Y : Submodule K W) + finrank K U := by
  have h₁ := finrank_mono (sup_le_sup_left h Y)
  rw [sup_comm Y X, sup_comm Y U] at h₁
  have h₂ := X.finrank_sup_add_finrank_inf_eq Y
  have h₃ := U.finrank_sup_add_finrank_inf_eq Y
  omega

lemma grow_right (h : X ≤ U) (ht : test T A Y X) (he : U ⊔ Y = X ⊔ Y) :
    test T A Y U := by
  have h₁ := grow_left (Y := (Y.comap T).map A) h
  rw [inf_comm U,inf_comm X] at h₁
  have h₂ := Y.finrank_sup_add_finrank_inf_eq U
  have h₃ := Y.finrank_sup_add_finrank_inf_eq X
  rw [sup_comm Y U,he,sup_comm X Y] at h₂
  unfold test demand at ht ⊢
  omega

lemma strict_drop {g : W →ₗ[K] K} (hg : hits H g) (hd : D ≤ H) (hk : D ≤ g.ker)
    (hne : H ≠ ⊥) : finrank K D < finrank K H := by
  obtain ⟨x,hx,hux⟩ := hg hne
  exact finrank_lt_finrank_of_lt (lt_of_le_not_ge hd fun hl => hux (hk (hl hx)))

end Schedule
#print axioms Schedule.necessary
#print axioms Schedule.strict_drop
