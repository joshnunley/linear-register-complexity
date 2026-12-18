import CutDimensions

/-! A legal linear write along a line is identity plus a rank-at-most-one tensor
u ⊗ f. We distinguish a forced final write from a reusable direction. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable {u : W} {X Y L : Submodule K W} {w : Word K W} {T A : V →ₗ[K] W}

def update (u : W) (f : W →ₗ[K] K) : W →ₗ[K] W :=
  LinearMap.id + f.smulRight u

lemma formula (u : W) (f : W →ₗ[K] K) (z : W) :
    update u f z = z + f z • u := rfl

lemma allowed (u : W) (f : W →ₗ[K] K) : legal (K ∙ u) (update u f) := by
  intro z
  rw [formula,add_sub_cancel_left]
  exact mem_span_singleton.mpr ⟨_,rfl⟩

lemma smaller {F : W →ₗ[K] W} (hf : legal L F) :
    demand (F.comp T) A X Y ≤ demand T A (L ⊔ X) Y := by
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  refine ⟨⟨x,?_,rfl⟩,hy⟩
  exact mem_sup.mpr ⟨_,L.neg_mem (hf (T x)),F (T x),hx,by simp⟩

lemma decompose (c : W →ₗ[K] K) (hc : c u = 1)
    (hz : ∀ z ∈ X, c z = 0) {z : W} (he : z ∈ K ∙ u ⊔ X) :
    z - c z • u ∈ X := by
  obtain ⟨v,hv,y,hy,rfl⟩ := mem_sup.mp he
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
  simpa [map_add,map_smul,hc,hz _ hy] using hy

lemma forced_same (c : W →ₗ[K] K) (hc : c u = 1)
    (hz : ∀ z ∈ X ⊔ Y, c z = 0) : (K ∙ u ⊔ X) ⊓ Y ≤ X ⊓ Y := by
  rintro z ⟨h₁,h₂⟩
  obtain ⟨v,hv,y,hy,he⟩ := mem_sup.mp h₁
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
  have h₀ := hz z ((le_sup_right : Y ≤ X ⊔ Y) h₂)
  rw [← he, map_add,map_smul,hz _ ((le_sup_left : X ≤ X ⊔ Y) hy),hc,
    smul_eq_mul,mul_one,add_zero] at h₀
  refine ⟨?_,h₂⟩
  rwa [← he,h₀,zero_smul,zero_add]

variable [FiniteDimensional K W]

theorem forced (hu : u ∉ space w) (h : fits ((K ∙ u) :: w) T A) :
    ∃ f : W →ₗ[K] K, fits w ((update u f).comp T) A := by
  obtain ⟨B,hB⟩ := factor (initial h)
  obtain ⟨c,hc,hz⟩ := separate hu
  let f := c.comp B - c
  refine ⟨f,?_,?_⟩
  · intro x
    have he : f (T x) = c (A x - T x) := by simp [f,hB]
    rw [LinearMap.comp_apply,formula,he,← sub_sub]
    exact decompose c hc hz (h.1 x)
  · rintro p s rfl
    have ht := h.2 ((K ∙ u)::p) s rfl
    rw [join] at hz
    exact (finrank_mono (smaller (T := T) (A := A) (X := space p) (Y := space s)
      (allowed u f))).trans (ht.trans (finrank_mono (forced_same c hc hz)))

lemma free_capacity (hu : u ∉ X) :
    finrank K ((K ∙ u ⊔ X) ⊓ Y : Submodule K W) ≤ finrank K (X ⊓ Y : Submodule K W) + 1 := by
  have h := grow_left (Y := Y) (le_sup_right : X ≤ K ∙ u ⊔ X)
  rw [sup_comm (K ∙ u) X, finrank_sup_span_singleton hu] at h
  rw [sup_comm (K ∙ u) X]
  omega

theorem free (hu : u ∈ space w) (hn : u ≠ 0) (h : fits ((K ∙ u) :: w) T A) :
    ∃ f : W →ₗ[K] K, fits w ((update u f).comp T) A := by
  obtain ⟨B,hB⟩ := factor (initial h)
  obtain ⟨c,hc,_,hz⟩ := prefixes (X := ⊥) (x := u) w (by simp [hn])
  simp only [bot_sup_eq] at hz
  obtain ⟨g,hg⟩ := two_flags w T A (K ∙ u)
  let f := g.comp B - c
  refine ⟨f,?_,?_⟩
  · intro x
    have hx := h.1 x
    rw [space_cons,sup_eq_right.mpr ((span_singleton_le_iff_mem u _).mpr hu)] at hx
    rw [LinearMap.comp_apply,formula,← sub_sub]
    exact (space w).sub_mem hx ((space w).smul_mem _ hu)
  · intro p s he
    have ht := h.2 ((K ∙ u) :: p) s (by simp [he])
    have hr := smaller (T := T) (A := A) (X := space p) (Y := space s) (allowed u f)
    unfold test at ht ⊢
    rw [space_cons] at ht
    by_cases hp : u ∈ space p
    · have hh := (finrank_mono hr).trans ht
      rw [sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr hp)] at hh
      exact hh
    have hal : demand ((update u f).comp T) A (space p) (space s) ≤ g.ker := by
      rintro _ ⟨⟨x,hx,rfl⟩,_⟩
      have hb := hz p s he hp _ (show update u f (T x) ∈ space p from hx)
      rw [formula,map_add,map_smul,hc,smul_eq_mul,mul_one] at hb
      simpa [f,hB,LinearMap.mem_ker] using hb
    by_cases hd : demand T A (K ∙ u ⊔ space p) (space s) = ⊥
    · have le := finrank_mono hr
      rw [hd,finrank_bot] at le
      exact le.trans (Nat.zero_le _)
    have hl := strict_drop (hg p s he) hr hal hd
    exact Nat.le_of_lt_succ (hl.trans_le (ht.trans (free_capacity hp)))

theorem peel (hn : u ≠ 0) (h : fits ((K ∙ u) :: w) T A) :
    ∃ f : W →ₗ[K] K, fits w ((update u f).comp T) A := by
  by_cases hu : u ∈ space w
  · exact free hu hn h
  · exact forced hu h

end Schedule
#print axioms Schedule.forced
#print axioms Schedule.free
#print axioms Schedule.peel
