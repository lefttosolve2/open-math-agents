import OMAStatements.S_mo_389791

open OMA.S_mo_389791

namespace Mo389791

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def R (L : ℕ → Module.End ℂ V) (n : ℕ) : Module.End ℂ V :=
  L (n+3) + (2 : ℂ) • L (n+2) + L (n+1)

def S (L : ℕ → Module.End ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ (n : ℕ) (a : V), v = R L n a}

def T (L : ℕ → Module.End ℂ V) : Module.End ℂ V := L 1 + L 0

def X (L : ℕ → Module.End ℂ V) : Module.End ℂ V := L 2 + L 1

def Comm (L : ℕ → Module.End ℂ V) : Prop :=
  ∀ (m n : ℕ) (a : V), L m (L n a) - L n (L m a) =
    ((n : ℂ) - (m : ℂ)) • L (n+m) a

lemma mem_R (L : ℕ → Module.End ℂ V) (n : ℕ) (a : V) :
    R L n a ∈ S L :=
  Submodule.subset_span ⟨n, a, rfl⟩

lemma comm_T (L : ℕ → Module.End ℂ V) (h : Comm L) (k : ℕ) (a : V) :
    T L (L k a) - L k (T L a) =
      ((k : ℂ) - 1) • L (k+1) a + (k : ℂ) • L k a := by
  calc
    _ = (L 1 (L k a) - L k (L 1 a)) + (L 0 (L k a) - L k (L 0 a)) := by
      simp only [T, LinearMap.add_apply, map_add]
      abel
    _ = _ := by rw [h 1 k a, h 0 k a]; simp

lemma comm_X (L : ℕ → Module.End ℂ V) (h : Comm L) (k : ℕ) (a : V) :
    X L (L k a) - L k (X L a) =
      ((k : ℂ) - 2) • L (k+2) a + ((k : ℂ) - 1) • L (k+1) a := by
  calc
    _ = (L 2 (L k a) - L k (L 2 a)) + (L 1 (L k a) - L k (L 1 a)) := by
      simp only [X, LinearMap.add_apply, map_add]
      abel
    _ = _ := by rw [h 2 k a, h 1 k a]; simp

lemma comm_R_expand (L : ℕ → Module.End ℂ V) (F : Module.End ℂ V)
    (n : ℕ) (a : V) :
    F (R L n a) - R L n (F a) =
      (F (L (n+3) a) - L (n+3) (F a)) +
        (2 : ℂ) • (F (L (n+2) a) - L (n+2) (F a)) +
        (F (L (n+1) a) - L (n+1) (F a)) := by
  simp only [R, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  module

lemma comm_TR (L : ℕ → Module.End ℂ V) (h : Comm L) (n : ℕ) (a : V) :
    T L (R L n a) - R L n (T L a) =
      ((n : ℂ) + 2) • R L (n+1) a + ((n : ℂ) + 1) • R L n a := by
  rw [comm_R_expand, comm_T L h, comm_T L h, comm_T L h]
  simp only [R, LinearMap.add_apply, LinearMap.smul_apply, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one, Nat.add_assoc]
  module

lemma comm_XR (L : ℕ → Module.End ℂ V) (h : Comm L) (n : ℕ) (a : V) :
    X L (R L n a) - R L n (X L a) =
      ((n : ℂ) + 1) • R L (n+2) a + (n : ℂ) • R L (n+1) a := by
  rw [comm_R_expand, comm_X L h, comm_X L h, comm_X L h]
  simp only [R, LinearMap.add_apply, LinearMap.smul_apply, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one, Nat.add_assoc]
  module

lemma stable (L : ℕ → Module.End ℂ V) (F : Module.End ℂ V)
    (h : ∀ n a, F (R L n a) - R L n (F a) ∈ S L)
    {a : V} (ha : a ∈ S L) : F a ∈ S L := by
  have le : S L ≤ (S L).comap F := by
    apply Submodule.span_le.mpr
    rintro v ⟨n, b, rfl⟩
    change F (R L n b) ∈ S L
    have hh := (S L).add_mem (h n b) (mem_R L n (F b))
    simpa only [sub_add_cancel] using hh
  exact le ha

lemma stable_T (L : ℕ → Module.End ℂ V) (h : Comm L)
    {a : V} (ha : a ∈ S L) : T L a ∈ S L := by
  apply stable L (T L) _ ha
  intro n b
  rw [comm_TR L h]
  exact (S L).add_mem ((S L).smul_mem _ (mem_R L _ _))
    ((S L).smul_mem _ (mem_R L _ _))

lemma stable_X (L : ℕ → Module.End ℂ V) (h : Comm L)
    {a : V} (ha : a ∈ S L) : X L a ∈ S L := by
  apply stable L (X L) _ ha
  intro n b
  rw [comm_XR L h]
  exact (S L).add_mem ((S L).smul_mem _ (mem_R L _ _))
    ((S L).smul_mem _ (mem_R L _ _))

lemma comm_TX (L : ℕ → Module.End ℂ V) (h : Comm L) (a : V) :
    T L (X L a) - X L (T L a) = R L 0 a := by
  calc
    _ = (T L (L 2 a) - L 2 (T L a)) + (T L (L 1 a) - L 1 (T L a)) := by
      simp only [X, LinearMap.add_apply, map_add]
      abel
    _ = _ := by
      rw [comm_T L h, comm_T L h]
      norm_num [R, LinearMap.add_apply, LinearMap.smul_apply]

lemma step (L : ℕ → Module.End ℂ V) (h : Comm L) (a : V) (d : ℂ)
    (hw : L 0 a = d • a) (ha : T L a ∈ S L) (n : ℕ) :
    T L (L (n+1) a) ∈ S L := by
  have h1 : T L (L 1 a) ∈ S L := by
    have eq : L 1 a = T L a - d • a := by
      simp [T, hw]
    rw [eq, map_sub, map_smul]
    exact (S L).sub_mem (stable_T L h ha) ((S L).smul_mem d ha)
  have h2 : T L (L 2 a) ∈ S L := by
    have hx : T L (X L a) ∈ S L := by
      have hh := (S L).add_mem (mem_R L 0 a) (stable_X L h ha)
      rw [← comm_TX L h a, sub_add_cancel] at hh
      exact hh
    have eq : L 2 a = X L a - L 1 a := by simp [X]
    rw [eq, map_sub]
    exact (S L).sub_mem hx h1
  have pair : ∀ k : ℕ, T L (L (k+1) a) ∈ S L ∧ T L (L (k+2) a) ∈ S L := by
    intro k
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hh := stable_T L h (mem_R L k a)
      simp only [R, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul] at hh
      have hh' := (S L).sub_mem hh
        ((S L).add_mem ((S L).smul_mem (2 : ℂ) ih.2) ih.1)
      rw [add_assoc, add_sub_cancel_right] at hh'
      exact hh'
  exact (pair n).1

lemma words (L : ℕ → Module.End ℂ V) (h : Comm L) (vac : V)
    (h0 : L 0 vac = 0) (h1 : L 1 vac = 0) (ns : List ℕ) :
    let a := ns.foldr (fun n v => L (n+1) v) vac
    (∃ d : ℂ, L 0 a = d • a) ∧ T L a ∈ S L := by
  induction ns with
  | nil =>
    exact ⟨⟨0, by simpa using h0⟩, by simpa [T, h0, h1] using (S L).zero_mem⟩
  | cons n ns ih =>
    let a := ns.foldr (fun n v => L (n+1) v) vac
    change (∃ d : ℂ, L 0 (L (n+1) a) = d • L (n+1) a) ∧
      T L (L (n+1) a) ∈ S L
    obtain ⟨⟨d, hw⟩, ha⟩ := ih
    refine ⟨⟨((n+1 : ℕ) : ℂ) + d, ?_⟩, step L h a d hw ha n⟩
    have hc := h 0 (n+1) a
    simp only [Nat.cast_zero, sub_zero, Nat.add_zero] at hc
    calc
      _ = ((n+1 : ℕ) : ℂ) • L (n+1) a + L (n+1) (L 0 a) :=
        (sub_eq_iff_eq_add).mp hc
      _ = _ := by rw [hw, map_smul, add_smul]

end Mo389791

theorem OMA.solution : type_of% @OMA.S_mo_389791.main := by
  intro V _ _ L vac h h0 h1 hspan b
  change Mo389791.T L b ∈ Mo389791.S L
  have le : Submodule.span ℂ (Set.range fun ns : List ℕ =>
      ns.foldr (fun n v => L (n+1) v) vac) ≤
      (Mo389791.S L).comap (Mo389791.T L) := by
    apply Submodule.span_le.mpr
    rintro v ⟨ns, rfl⟩
    exact (Mo389791.words L h vac h0 h1 ns).2
  rw [hspan] at le
  exact le Submodule.mem_top
