import Reset

/-! Auxiliary information with any finite alphabet, without requiring
a vector space structure. A fixed message selects a whole program.
Dynamic storage can be read and changed in every slot. In both cases
the message at initialization must be a function of the initial state. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

variable {S : Type} {P : W → W}

def step (S : Type) (U : Submodule K W) (f : W × S → W × S) :=
  ∀ z, (f z).1 - z.1 ∈ U

def path (S : Type) : Word K W → (W × S → W × S) → Prop
  | [], F => F = id
  | U :: v, F => ∃ f g, step S U f ∧ path S v g ∧ F = g ∘ f

def dynamic (S : Type) (w : Word K W) (P : W → W) :=
  ∃ (a : W → S) (F : W × S → W × S), path S w F ∧ ∀ y, P y = (F (y,a y)).1

def fixed (S : Type) (w : Word K W) (P : W → W) :=
  ∃ (a : W → S) (f : S → W → W), (∀ i, program w (f i)) ∧ ∀ y, P y = f (a y) y

lemma constant_path (f : S → W → W) (h : ∀ i, program w (f i)) :
    path S w (fun z => (f z.2 z.1,z.2)) := by
  induction w generalizing f with
  | nil =>
    rw [path]
    funext z
    have he := h z.2
    rw [program] at he
    rw [he]
    rfl
  | cons U w ih =>
    simp only [program] at h
    choose g t hg ht he using h
    rw [path]
    refine ⟨fun z => (g z.2 z.1,z.2),_,fun z => hg z.2 z.1,ih t ht,?_⟩
    funext z
    simp [he]

theorem fixed_dynamic (h : fixed S w P) : dynamic S w P := by
  obtain ⟨a,f,hf,he⟩ := h
  exact ⟨a,_,constant_path f hf,he⟩

lemma path_moves {F : W × S → W × S} (h : path S w F) :
    step S (space w) F := by
  induction w generalizing F with
  | nil => rw [path] at h; subst F; intro z; simp
  | cons U w ih =>
    rw [path] at h
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    intro z
    exact mem_sup.mpr ⟨_,hf z,_,ih hg (f z),by simp [sub_add_sub_cancel']⟩

lemma path_split (p s : Word K W) {F : W × S → W × S} (h : path S (p ++ s) F) :
    ∃ f g, path S p f ∧ path S s g ∧ F = g ∘ f := by
  induction p generalizing F with
  | nil => exact ⟨id,F,rfl,h,rfl⟩
  | cons U p ih =>
    rw [List.cons_append,path] at h
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    obtain ⟨r,t,hr,ht,rfl⟩ := ih hg
    exact ⟨r ∘ f,t,⟨f,r,hf,hr,rfl⟩,ht,rfl⟩

lemma dynamic_two (p s : Word K W) (h : dynamic S (p ++ s) P) :
    fixed S [space p,space s] P := by
  obtain ⟨a,F,hF,he⟩ := h
  obtain ⟨f,g,hf,hg,rfl⟩ := path_split p s hF
  let before (x : W) := f (x,a x)
  let after (i : S) (x : W) := (g (x,i)).1
  refine ⟨fun x => (before x).2,fun i x => after i (before x).1,?_,he⟩
  intro i
  exact ⟨fun x => (before x).1,after i,fun x => path_moves hf (x,a x),
    ⟨after i,id,fun x => path_moves hg (x,i),rfl,rfl⟩,rfl⟩

lemma dynamic_one (h : dynamic S w P) : program [space w] P := by
  obtain ⟨a,F,hF,he⟩ := h
  exact ⟨P,id,fun x => (he x).symm ▸ path_moves hF (x,a x),rfl,rfl⟩

end Schedule
#print axioms Schedule.fixed_dynamic
#print axioms Schedule.dynamic_two
