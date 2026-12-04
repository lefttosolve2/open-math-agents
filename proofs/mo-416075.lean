import OMAStatements.S_mo_416075

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Preadditive HomologicalComplex

noncomputable section

namespace OMA.S_mo_416075

abbrev Z := ModuleCat.of ℤ ℤ

def scalar (n : ℤ) : Z ⟶ Z := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ n)

@[simp] theorem scalar_apply (n x : ℤ) : scalar n x = n * x := rfl

theorem scalar_ext {f g : Z ⟶ Z} (h : f 1 = g 1) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hf := f.hom.map_smul x (1 : ℤ)
  have hg := g.hom.map_smul x (1 : ℤ)
  change f (x * 1) = x * f 1 at hf
  change g (x * 1) = x * g 1 at hg
  rw [mul_one] at hf hg
  change f x = g x
  rw [hf, hg, h]

@[simp] theorem scalar_comp (n m : ℤ) :
    scalar n ≫ scalar m = scalar (m * n) := by
  apply scalar_ext
  change m * (n * 1) = (m * n) * 1
  simp

theorem scalar_comp_assoc {M : ModuleCat ℤ} (n m : ℤ) (f : Z ⟶ M) :
    scalar n ≫ scalar m ≫ f = scalar (m * n) ≫ f := by
  rw [← Category.assoc, scalar_comp]

@[simp] theorem scalar_zero : scalar 0 = 0 := by
  apply scalar_ext
  change (0 : ℤ) * 1 = 0
  simp

@[simp] theorem scalar_one : scalar 1 = 𝟙 Z := by
  apply scalar_ext
  change (1 : ℤ) * 1 = 1
  simp

private theorem step : (ComplexShape.down ℤ).Rel 1 0 := by decide
private theorem distinct : (1 : ℤ) ≠ 0 := by decide

def C (n : ℤ) : Ch := double (scalar n) step

def top (n : ℤ) : (C n).X 1 ≅ Z := doubleXIso₀ (scalar n) step
def bot (n : ℤ) : (C n).X 0 ≅ Z := doubleXIso₁ (scalar n) step distinct

theorem differential (n : ℤ) :
    (C n).d 1 0 = (top n).hom ≫ scalar n ≫ (bot n).inv :=
  double_d (scalar n) step distinct

theorem d_zero_row (n : ℤ) (j : ℤ) : (C n).d 0 j = 0 :=
  double_d_eq_zero₀ (scalar n) step 0 j (Ne.symm distinct)

theorem d_zero_column (n : ℤ) (i : ℤ) : (C n).d i 1 = 0 :=
  double_d_eq_zero₁ (scalar n) step i 1 distinct

def mapC {n m : ℤ} (a b : ℤ) (h : m * a = b * n) : C n ⟶ C m :=
  mkHomFromDouble step distinct
    (scalar a ≫ (top m).inv) (scalar b ≫ (bot m).inv)
    (by simp [differential, h]) (by intro j _; simp [d_zero_row])

@[simp] theorem mapC_top {n m a b : ℤ} (h : m * a = b * n) :
    (mapC a b h).f 1 = (top n).hom ≫ scalar a ≫ (top m).inv := by
  rw [mapC, mkHomFromDouble_f₀]
  rfl

@[simp] theorem mapC_bot {n m a b : ℤ} (h : m * a = b * n) :
    (mapC a b h).f 0 = (bot n).hom ≫ scalar b ≫ (bot m).inv := by
  rw [mapC, mkHomFromDouble_f₁]
  rfl

theorem C_hom_ext {n m : ℤ} {f g : C n ⟶ C m}
    (h₁ : f.f 1 = g.f 1) (h₀ : f.f 0 = g.f 0) : f = g :=
  from_double_hom_ext h₁ h₀

@[simp] theorem mapC_id (n : ℤ) : mapC (n := n) (m := n) 1 1 (by ring) = 𝟙 (C n) := by
  apply C_hom_ext <;> simp

@[simp] theorem mapC_zero (n m : ℤ) : mapC (n := n) (m := m) 0 0 (by ring) = 0 := by
  apply C_hom_ext <;> simp

theorem mapC_comp {n m k a b x y : ℤ} (h : m * a = b * n) (hh : k * x = y * m) :
    mapC a b h ≫ mapC x y hh =
      mapC (n := n) (m := k) (x * a) (y * b) (by linear_combination a * hh + y * h) := by
  apply C_hom_ext <;> simp [scalar_comp_assoc]

theorem mapC_add {n m a b x y : ℤ} (h : m * a = b * n) (hh : m * x = y * n) :
    mapC a b h + mapC x y hh =
      mapC (n := n) (m := m) (a + x) (b + y) (by linear_combination h + hh) := by
  have hs (i j : ℤ) : scalar i + scalar j = scalar (i + j) := by
    apply scalar_ext
    change i * 1 + j * 1 = (i + j) * 1
    simp
  apply C_hom_ext <;> simp [← comp_add, ← add_comp, hs]

theorem scalar_onto (f : Z ⟶ Z) : f = scalar (f 1) := by
  apply scalar_ext
  rw [scalar_apply, mul_one]

theorem mapC_onto {n m : ℤ} (f : C n ⟶ C m) :
    ∃ (a b : ℤ) (h : m * a = b * n), f = mapC a b h := by
  let f₁ := (top n).inv ≫ f.f 1 ≫ (top m).hom
  let f₀ := (bot n).inv ≫ f.f 0 ≫ (bot m).hom
  let a : ℤ := f₁ 1
  let b : ℤ := f₀ 1
  have e₁ : f₁ = scalar a := scalar_onto _
  have e₀ : f₀ = scalar b := scalar_onto _
  have r₁ : f.f 1 = (top n).hom ≫ scalar a ≫ (top m).inv := by rw [← e₁]; simp [f₁]
  have r₀ : f.f 0 = (bot n).hom ≫ scalar b ≫ (bot m).inv := by rw [← e₀]; simp [f₀]
  have comm := f.comm 1 0
  rw [r₁, r₀, differential, differential] at comm
  have transported := congrArg (fun g => (top n).inv ≫ g ≫ (bot m).hom) comm
  have numeric : scalar (m * a) = scalar (b * n) := by simpa using transported
  have h : m * a = b * n := by
    have eval := congrArg (fun g : Z ⟶ Z => g 1) numeric
    change (m * a) * 1 = (b * n) * 1 at eval
    simpa only [mul_one] using eval
  exact ⟨a, b, h, C_hom_ext (by simpa using r₁) (by simpa using r₀)⟩

def homData (n m r : ℤ) (i j : ℤ) : (C n).X i ⟶ (C m).X j :=
  if hi : i = 0 then
    if hj : j = 1 then
      eqToHom (congrArg (C n).X hi) ≫ (bot n).hom ≫ scalar r ≫
        (top m).inv ≫ eqToHom (congrArg (C m).X hj.symm)
    else 0
  else 0

@[simp] theorem homData_01 (n m r : ℤ) :
    homData n m r 0 1 = (bot n).hom ≫ scalar r ≫ (top m).inv := by
  simp [homData]

theorem delta (n m r : ℤ) :
    Homotopy.nullHomotopicMap (homData n m r) =
      mapC (n := n) (m := m) (r * n) (m * r) (by ring) := by
  have next : (ComplexShape.down ℤ).Rel 2 1 := by decide
  have prev : (ComplexShape.down ℤ).Rel 0 (-1) := by decide
  apply C_hom_ext
  · rw [Homotopy.nullHomotopicMap_f next step, d_zero_column]
    simp [differential, scalar_comp_assoc]
  · rw [Homotopy.nullHomotopicMap_f step prev, d_zero_row]
    simp [differential, scalar_comp_assoc]

theorem mapQ_delta (n m r : ℤ) :
    Q.map (mapC (n := n) (m := m) (r * n) (m * r) (by ring)) = 0 := by
  rw [← delta]
  refine (HomotopyCategory.quotient_map_eq_zero_iff _).2 ⟨Homotopy.nullHomotopy _ ?_⟩
  intro i j h
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 1
    · subst j; exact (h step).elim
    · simp [homData, hj]
  · simp [homData, hi]

theorem mapQ_eq {n m : ℤ} {f g : C n ⟶ C m} (r : ℤ)
    (h : f - g = mapC (n := n) (m := m) (r * n) (m * r) (by ring)) :
    Q.map f = Q.map g := by
  have hh := congrArg (fun e => Q.map e) h
  rw [Q.map_sub, mapQ_delta, sub_eq_zero] at hh
  exact hh


theorem mapC_sub {n m a b x y : ℤ} (h : m * a = b * n) (hh : m * x = y * n) :
    mapC a b h - mapC x y hh =
      mapC (n := n) (m := m) (a - x) (b - y) (by linear_combination h - hh) := by
  have hs (i j : ℤ) : scalar i - scalar j = scalar (i - j) := by
    apply scalar_ext
    change i * 1 - j * 1 = (i - j) * 1
    simp
  apply C_hom_ext <;> simp [← comp_sub, ← sub_comp, hs]

theorem mapQ_mod {n m a b x y : ℤ} (h : m * a = b * n) (hh : m * x = y * n)
    (r : ℤ) (ha : a - x = r * n) (hb : b - y = m * r) :
    Q.map (mapC a b h) = Q.map (mapC x y hh) := by
  apply mapQ_eq r
  simp only [mapC_sub, ha, hb]

theorem C_nonzero (n : ℤ) : ¬ IsZero (C n) := by
  intro zero
  have h := congrArg (fun g : C n ⟶ C n => (top n).inv ≫ g.f 1 ≫ (top n).hom)
    ((IsZero.iff_id_eq_zero _).mp zero)
  have eq : 𝟙 Z = 0 := by simpa using h
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg (fun f : Z ⟶ Z => f 1) eq)

theorem Q_nonzero (n : ℤ) (h : ∀ r : ℤ, n * r ≠ 1) : ¬ IsZero (Q.obj (C n)) := by
  intro zero
  obtain ⟨ht⟩ := (HomotopyCategory.isZero_quotient_obj_iff (C n)).1 zero
  have eq := ht.comm 0
  have rel : (ComplexShape.down ℤ).Rel 0 (-1) := by decide
  rw [dNext_eq _ rel, prevD_eq _ step, d_zero_row, differential] at eq
  simp only [zero_comp, zero_add, zero_f_apply, add_zero, id_f] at eq
  let x : Z ⟶ Z := (bot n).inv ≫ ht.hom 0 1 ≫ (top n).hom
  have ee := congrArg (fun g => (bot n).inv ≫ g ≫ (bot n).hom) eq
  have ex : 𝟙 Z = x ≫ scalar n := by simpa [x] using ee
  rw [scalar_onto x, scalar_comp] at ex
  have eval := congrArg (fun f : Z ⟶ Z => f 1) ex
  change 1 = (n * x 1) * 1 at eval
  exact h _ (by simpa only [mul_one] using eval.symm)

theorem indecomp_of_projectors {D : Type*} [Category D] [Preadditive D]
    [HasBinaryBiproducts D] {X : D} (h : ¬ IsZero X)
    (proj : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨h, ?_⟩
  intro Y W i
  let p : X ⟶ X := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
  have hp : p ≫ p = p := by simp [p]
  rcases proj p hp with hz | hi
  · left
    rw [IsZero.iff_id_eq_zero]
    have hp' := congrArg (fun g => biprod.inl ≫ i.inv ≫ g ≫ i.hom ≫ biprod.fst) hz
    simpa [p] using hp'
  · right
    rw [IsZero.iff_id_eq_zero]
    have hp' := congrArg (fun g => biprod.inr ≫ i.inv ≫ g ≫ i.hom ≫ biprod.snd) hi
    simpa [p] using hp'.symm

theorem endC {n : ℤ} (hn : n ≠ 0) (f : C n ⟶ C n) :
    ∃ a : ℤ, f = mapC (n := n) (m := n) a a (by ring) := by
  obtain ⟨a, b, h, rfl⟩ := mapC_onto f
  have hEq : a = b := mul_left_cancel₀ hn (by simpa [mul_comm b n] using h)
  subst b
  exact ⟨a, rfl⟩

theorem C_indecomposable (n : ℤ) (hn : n ≠ 0) : Indecomposable (C n) := by
  apply indecomp_of_projectors (C_nonzero n)
  intro f hf
  obtain ⟨a, rfl⟩ := endC hn f
  rw [mapC_comp] at hf
  have hh := congrArg (fun g : C n ⟶ C n => (top n).inv ≫ g.f 1 ≫ (top n).hom) hf
  have zz : scalar (a * a) = scalar a := by simpa using hh
  have eval := congrArg (fun f : Z ⟶ Z => f 1) zz
  change (a * a) * 1 = a * 1 at eval
  have ha : a * (a - 1) = 0 := by simp only [mul_one] at eval; linear_combination eval
  rcases mul_eq_zero.mp ha with hz | ho
  · subst a; exact Or.inl (mapC_zero n n)
  · have hv : a = 1 := by omega
    subst a
    exact Or.inr (mapC_id n)

theorem Q2_indecomposable : Indecomposable (Q.obj (C 2)) := by
  apply indecomp_of_projectors (Q_nonzero 2 (by intro r; omega))
  intro f _
  have outf := HomotopyCategory.quotient_map_out f
  obtain ⟨a, ha⟩ := endC (n := 2) (by decide) f.out
  have parity : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
  rw [← outf, ha]
  rcases parity with ev | od
  · left
    have h := mapQ_mod (n := 2) (m := 2) (a := a) (b := a) (x := 0) (y := 0)
      (by ring) (by ring) (a / 2) (by omega) (by omega)
    rw [mapC_zero, Q.map_zero] at h
    exact h
  · right
    have h := mapQ_mod (n := 2) (m := 2) (a := a) (b := a) (x := 1) (y := 1)
      (by ring) (by ring) (a / 2) (by omega) (by omega)
    rw [mapC_id, Q.map_id] at h
    exact h

theorem Q1_zero : IsZero (Q.obj (C 1)) := by
  rw [IsZero.iff_id_eq_zero]
  simpa using mapQ_delta 1 1 1

private def p2 : C 6 ⟶ C 2 := mapC 3 1 (by decide)
private def p3 : C 6 ⟶ C 3 := mapC 2 1 (by decide)
private def i2 : C 2 ⟶ C 6 := mapC 1 3 (by decide)
private def i3 : C 3 ⟶ C 6 := mapC (-1) (-2) (by decide)

def Q6_split : Q.obj (C 6) ≅ Q.obj (C 2) ⊞ Q.obj (C 3) := by
  let b : BinaryBicone (Q.obj (C 2)) (Q.obj (C 3)) :=
    { pt := Q.obj (C 6)
      fst := Q.map p2
      snd := Q.map p3
      inl := Q.map i2
      inr := Q.map i3
      inl_fst := by
        rw [← Q.map_comp, i2, p2, mapC_comp]
        have h := mapQ_mod (n := 2) (m := 2) (a := 3) (b := 3) (x := 1) (y := 1)
          (by decide) (by decide) 1 (by decide) (by decide)
        simpa using h
      inl_snd := by
        rw [← Q.map_comp, i2, p3, mapC_comp]
        have h := mapQ_mod (n := 2) (m := 3) (a := 2) (b := 3) (x := 0) (y := 0)
          (by decide) (by decide) 1 (by decide) (by decide)
        simpa using h
      inr_fst := by
        rw [← Q.map_comp, i3, p2, mapC_comp]
        have h := mapQ_mod (n := 3) (m := 2) (a := -3) (b := -2) (x := 0) (y := 0)
          (by decide) (by decide) (-1) (by decide) (by decide)
        simpa using h
      inr_snd := by
        rw [← Q.map_comp, i3, p3, mapC_comp]
        have h := mapQ_mod (n := 3) (m := 3) (a := -2) (b := -2) (x := 1) (y := 1)
          (by decide) (by decide) (-1) (by decide) (by decide)
        simpa using h }
  have total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
    change Q.map p2 ≫ Q.map i2 + Q.map p3 ≫ Q.map i3 = 𝟙 _
    rw [← Q.map_comp, ← Q.map_comp, ← Q.map_add, ← Q.map_id]
    congr 1
    rw [p2, p3, i2, i3, mapC_comp, mapC_comp, mapC_add]
    exact mapC_id 6
  exact biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b total)

def Q_reverseIso : Q.obj (C 2 ⊞ C 1) ≅ Q.obj (C 2) where
  hom := Q.map biprod.fst
  inv := Q.map biprod.inl
  hom_inv_id := by
    have h := congrArg (fun f : C 2 ⊞ C 1 ⟶ C 2 ⊞ C 1 => Q.map f)
      (biprod.total (X := C 2) (Y := C 1))
    have s : Q.map (biprod.snd : C 2 ⊞ C 1 ⟶ C 1) = 0 := Q1_zero.eq_of_tgt _ _
    simpa only [Q.map_add, Q.map_comp, s, zero_comp, add_zero, Q.map_id] using h
  inv_hom_id := by rw [← Q.map_comp, biprod.inl_fst, Q.map_id]

theorem both_fail :
    (∃ X : Ch, Indecomposable X ∧ ¬ Indecomposable (Q.obj X)) ∧
    (∃ X : Ch, ¬ Indecomposable X ∧ Indecomposable (Q.obj X)) := by
  constructor
  · refine ⟨C 6, C_indecomposable 6 (by decide), ?_⟩
    intro h
    rcases h.2 _ _ Q6_split with two | three
    · exact Q2_indecomposable.1 two
    · exact Q_nonzero 3 (by intro r; omega) three
  · refine ⟨C 2 ⊞ C 1, ?_, ?_⟩
    · intro h
      rcases h.2 _ _ (Iso.refl _) with two | one
      · exact C_nonzero 2 two
      · exact C_nonzero 1 one
    · refine ⟨fun h => Q2_indecomposable.1 (h.of_iso Q_reverseIso.symm), ?_⟩
      intro Y W e
      exact Q2_indecomposable.2 Y W (Q_reverseIso.symm.trans e)

end OMA.S_mo_416075

open OMA.S_mo_416075 in
theorem OMA.solution : type_of% @OMA.S_mo_416075.main := both_fail
