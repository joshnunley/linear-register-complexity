import CommonMeasurements
import AlphabetOptimum

/-! The cut confusion graph. Adjacency depends on a difference.
The graph specializes to the usual sequentialization graph for
one visit to each coordinate. A common linear measurement gives a
coloring. One cut supplies a matching linear clique. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}


def clash (w : Word K W) (T A : V →ₗ[K] W) (z : V) :=
  A z ≠ 0 ∧ ∃ p s, p ++ s = w ∧ z ∈ hidden T A (space p) (space s)

def clique (w : Word K W) (T A : V →ₗ[K] W) (C : Set V) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → clash w T A (x-y)

def stable (w : Word K W) (T A : V →ₗ[K] W) (I : Set V) :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ clash w T A (x-y)

def colors (w : Word K W) (T A : V →ₗ[K] W) {D : Type} (c : V → D) :=
  ∀ x y, clash w T A (x-y) → c x ≠ c y

variable [FiniteDimensional K W] [FiniteDimensional K V]

lemma linear_clique (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ C : Submodule K V, finrank K C = peak w T A ∧ clique w T A C := by
  obtain ⟨p,s,he,hp⟩ := peak_cut w T A
  let D := hidden T A (space p) (space s)
  obtain ⟨C,hc,hu,hi⟩ := relative_complement (inf_le_left : D ⊓ A.ker ≤ D)
  refine ⟨C,?_,?_⟩
  · have h₁ := (D ⊓ A.ker : Submodule K V).finrank_sup_add_finrank_inf_eq C
    rw [hu,hi,finrank_bot] at h₁
    have h₂ := rank_on A D
    rw [← image_hidden] at hp
    change finrank K (D.map A) = _ at hp
    omega
  · intro x hx y hy hne
    have hh := C.sub_mem hx hy
    refine ⟨?_,p,s,he,hc hh⟩
    intro h
    have hf : x-y ∈ (D ⊓ A.ker) ⊓ C := ⟨⟨hc hh,h⟩,hh⟩
    rw [hi,mem_bot,sub_eq_zero] at hf
    exact hne hf

omit [FiniteDimensional K W] [FiniteDimensional K V] in
lemma measured {L : Submodule K W} (hs : separated w T A L) :
    colors w T A (L.mkQ.comp A) := by
  rintro x y ⟨hn,p,s,he,hz⟩ h
  have ha : A (x - y) ∈ L := by
    rw [map_sub]
    exact (Submodule.Quotient.eq L).mp h
  have hh : A (x - y) ∈ demand T A (space p) (space s) ⊓ L :=
    ⟨⟨⟨_,hz.1,rfl⟩,hz.2⟩,ha⟩
  rw [hs p s he,mem_bot] at hh
  exact hn hh

theorem graph_spaces (w : Word K W) (T A : V →ₗ[K] W) :
    ∃ (C I : Submodule K V) (L : Submodule K W),
      finrank K C = peak w T A ∧ finrank K I + peak w T A = finrank K V ∧
      finrank K (W ⧸ L) = peak w T A ∧
      clique w T A C ∧ stable w T A I ∧ colors w T A (L.mkQ.comp A) := by
  obtain ⟨C,hc,hh⟩ := linear_clique w T A
  obtain ⟨L,hs,hl⟩ := common w T A
  let f := L.mkQ.comp A
  have hv : colors w T A f := measured hs
  have hi : stable w T A f.ker := by
    intro x hx y hy hz
    exact hv x y hz ((LinearMap.mem_ker.mp hx).trans (LinearMap.mem_ker.mp hy).symm)
  have hb : C ⊓ f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hz⟩
    by_contra hn
    exact hi x hz 0 f.ker.zero_mem (hh x hx 0 C.zero_mem hn)
  have h₁ := C.finrank_sup_add_finrank_inf_eq f.ker
  rw [hb,finrank_bot] at h₁
  have h₂ := (C ⊔ f.ker : Submodule K V).finrank_le
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := f.range.finrank_le
  exact ⟨C,f.ker,L,hc,by omega,hl,hh,hi,hv⟩

end Schedule
#print axioms Schedule.graph_spaces
