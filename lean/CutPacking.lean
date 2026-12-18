import BestRank

/-! Pair a successful input with an arbitrary hidden output. Shifting
the input by a representative of that output and recentering the cut
state gives an injection into the writable inputs times the capacity. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

def correct (T A : V →ₗ[K] W) (P : W → W) := {x : V // P (T x) = A x}

lemma centers (p s : Word K W) (T A : V →ₗ[K] W) :
    ∃ b : V → W, ∀ v ∈ valid (p ++ s) T A,
      b v - T v ∈ space p ∧ A v - b v ∈ space s := by
  classical
  have he (v : V) : ∃ z : W, v ∈ valid (p ++ s) T A →
      z - T v ∈ space p ∧ A v - z ∈ space s := by
    by_cases h : v ∈ valid (p ++ s) T A
    · change A v - T v ∈ space (p ++ s) at h
      rw [join] at h
      obtain ⟨x,hx,y,hy,he⟩ := mem_sup.mp h
      refine ⟨T v + x,fun _ => ⟨by simpa using hx,?_⟩⟩
      rwa [← sub_sub,← he,add_sub_cancel_left]
    exact ⟨0,fun hv => (h hv).elim⟩
  exact Classical.axiomOfChoice he

lemma representatives (X Y : Submodule K W) (T A : V →ₗ[K] W) :
    ∃ t : demand T A X Y → V,
      ∀ h, t h ∈ hidden T A X Y ∧ A (t h) = h.val := by
  refine Classical.axiomOfChoice (r := fun h : demand T A X Y => fun y : V =>
    y ∈ hidden T A X Y ∧ A y = h.val) ?_
  rintro ⟨h,hh⟩
  rw [← image_hidden] at hh
  exact hh

theorem pack (p s : Word K W) (T A : V →ₗ[K] W) {P : W → W}
    (h : program (p ++ s) P) :
    ∃ e : correct T A P × demand T A (space p) (space s) →
        valid (p ++ s) T A × (space p ⊓ space s : Submodule K W), Function.Injective e := by
  obtain ⟨f,g,hf,hg,rfl⟩ := split p s h
  obtain ⟨b,hb⟩ := centers p s T A
  obtain ⟨t,ht⟩ := representatives (space p) (space s) T A
  let Z := correct T A (g ∘ f) × demand T A (space p) (space s)
  let v (z : Z) := z.1.val + t z.2
  let c (z : Z) := f (T z.1.val)
  have h₁ (z : Z) : c z - T (v z) ∈ space p := by
    rw [show v z = z.1.val + t z.2 from rfl,map_add,← sub_sub]
    exact (space p).sub_mem (moves hf _) (ht z.2).1.1
  have h₂ (z : Z) : A (v z) - c z ∈ space s := by
    have he : g (c z) = A z.1.val := z.1.property
    unfold v
    rw [map_add,← he,add_sub_right_comm]
    exact (space s).add_mem (moves hg (c z)) (ht z.2).1.2
  have hv (z : Z) : v z ∈ valid (p ++ s) T A := by
    change A (v z) - T (v z) ∈ space (p ++ s)
    rw [join]
    exact mem_sup.mpr ⟨_,h₁ z,_,h₂ z,by simp [sub_add_sub_cancel']⟩
  have hc (z : Z) : c z - b (v z) ∈ (space p ⊓ space s : Submodule K W) := by
    obtain ⟨h₃,h₄⟩ := hb (v z) (hv z)
    exact ⟨by simpa using (space p).sub_mem (h₁ z) h₃,
      by simpa using (space s).sub_mem h₄ (h₂ z)⟩
  refine ⟨fun z => (⟨v z,hv z⟩,⟨c z - b (v z),hc z⟩),?_⟩
  intro z z' he
  have ev : v z = v z' := congrArg (fun a => a.1.val) he
  have ec : c z - b (v z) = c z' - b (v z') := congrArg (fun a => a.2.val) he
  rw [ev] at ec
  have eg : c z = c z' := sub_left_inj.mp ec
  have ea : A z.1.val = A z'.1.val :=
    z.1.property.symm.trans ((congrArg g eg).trans z'.1.property)
  have hh := congrArg A ev
  unfold v at hh ev
  rw [map_add,map_add,ea,(ht _).2,(ht _).2] at hh
  have et : z.2 = z'.2 := Subtype.ext (add_left_cancel hh)
  rw [et] at ev
  exact Prod.ext (Subtype.ext (add_right_cancel ev)) et

end Schedule
#print axioms Schedule.pack
