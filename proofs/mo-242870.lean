import OMAStatements.S_mo_242870

namespace OMA.S_mo_242870_Proof

open Matrix

private def transvectionSL {m : Type*} [DecidableEq m] [Fintype m]
    {S : Type*} [CommRing S] (i j : m) (hij : i ≠ j) (c : S) :
    SpecialLinearGroup m S :=
  ⟨transvection i j c, det_transvection_of_ne i j hij c⟩

private def transvectionSubgroup (m : Type*) [DecidableEq m] [Fintype m]
    (S : Type*) [CommRing S] : Subgroup (SpecialLinearGroup m S) :=
  Subgroup.closure { T | ∃ (i j : m) (hij : i ≠ j) (c : S), T = transvectionSL i j hij c }

private lemma transvectionSL_mem (m : Type*) [DecidableEq m] [Fintype m]
    (S : Type*) [CommRing S] (i j : m) (hij : i ≠ j) (c : S) :
    transvectionSL i j hij c ∈ transvectionSubgroup m S :=
  Subgroup.subset_closure ⟨i, j, hij, c, rfl⟩

private lemma surjective_sl_map_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    (n : ℕ) {f : R →+* S} (hf : Function.Bijective f) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin n) f) := by
  let e : R ≃+* S := RingEquiv.ofBijective f hf
  intro M
  have hdet : det ((e.symm : S →+* R).mapMatrix (M : Matrix (Fin n) (Fin n) S)) = 1 := by
    rw [← RingHom.map_det]
    simp [M.prop]
  refine ⟨⟨(e.symm : S →+* R).mapMatrix (M : Matrix (Fin n) (Fin n) S), hdet⟩, ?_⟩
  ext i j
  change f ((e.symm : S →+* R) (M i j)) = M i j
  exact e.apply_symm_apply (M i j)

private lemma surjective_sl_map_of_transvections {R S : Type*} [CommRing R] [CommRing S]
    (n : ℕ) {f : R →+* S} (hf : Function.Surjective f)
    (hgen : ∀ M : SpecialLinearGroup (Fin n) S, M ∈ transvectionSubgroup (Fin n) S) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin n) f) := by
  intro M
  have hle : transvectionSubgroup (Fin n) S ≤ (SpecialLinearGroup.map (n := Fin n) f).range := by
    rw [transvectionSubgroup, Subgroup.closure_le]
    rintro T ⟨i, j, hij, c, rfl⟩
    obtain ⟨r, rfl⟩ := hf c
    refine ⟨transvectionSL i j hij r, ?_⟩
    ext a b
    change f ((1 + single i j r) a b) = (1 + single i j (f r)) a b
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
    split_ifs <;> simp
  exact hle (hgen M)

private lemma left_row0_prod_mem {k : ℕ} {S : Type*} [CommRing S]
    (c : Fin (k + 1) → S) (l : List (Fin (k + 1))) :
    (l.map (fun j => transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod ∈
      transvectionSubgroup (Fin (k + 2)) S := by
  refine Subgroup.list_prod_mem _ ?_
  intro T hT
  rcases List.mem_map.mp hT with ⟨j, _, rfl⟩
  exact transvectionSL_mem _ _ _ _ _ _

private lemma left_row0_prod_mul_apply_zero {k : ℕ} {S : Type*} [CommRing S]
    (c : Fin (k + 1) → S) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (l : List (Fin (k + 1))) (hl : l.Nodup) (b : Fin (k + 2)) :
    (((l.map (fun j => transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod :
      Matrix (Fin (k + 2)) (Fin (k + 2)) S) * A) 0 b =
      A 0 b + ∑ j ∈ l.toFinset, c j * A j.succ b := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rcases List.nodup_cons.mp hl with ⟨hj, hl'⟩
    have hprod :
        ((((j :: l).map (fun j =>
          transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod :
            SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
          transvection 0 j.succ (c j) *
            ((l.map (fun j =>
              transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod :
                SpecialLinearGroup (Fin (k + 2)) S) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    have hne : ∀ (m : List (Fin (k + 1))) (a : Fin (k + 2)), a ≠ 0 →
        (((m.map (fun j =>
          transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod :
            Matrix (Fin (k + 2)) (Fin (k + 2)) S) * A) a b = A a b := by
      intro m a ha
      induction m with
      | nil => simp
      | cons x xs ihx =>
        have hp :
            ((((x :: xs).map (fun j =>
              transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod :
                SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
              transvection 0 x.succ (c x) *
                ((xs.map (fun j =>
                  transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod :
                    SpecialLinearGroup (Fin (k + 2)) S) := by
          rw [List.map_cons, List.prod_cons]
          rfl
        rw [hp, Matrix.mul_assoc, transvection_mul_apply_of_ne (ha := ha), ihx]
    have hj' : j ∉ l.toFinset := by simpa using hj
    rw [hprod, Matrix.mul_assoc, transvection_mul_apply_same, ih hl',
      hne l j.succ (Fin.succ_ne_zero j), List.toFinset_cons, Finset.sum_insert hj']
    ring

private lemma left_col0_prod_mem {k : ℕ} {S : Type*} [CommRing S]
    (d : Fin (k + 1) → S) (l : List (Fin (k + 1))) :
    (l.map (fun j => transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod ∈
      transvectionSubgroup (Fin (k + 2)) S := by
  refine Subgroup.list_prod_mem _ ?_
  intro T hT
  rcases List.mem_map.mp hT with ⟨j, _, rfl⟩
  exact transvectionSL_mem _ _ _ _ _ _

private lemma left_col0_prod_mul_apply_zero {k : ℕ} {S : Type*} [CommRing S]
    (d : Fin (k + 1) → S) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (l : List (Fin (k + 1))) (b : Fin (k + 2)) :
    (((l.map (fun j => transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod :
      Matrix (Fin (k + 2)) (Fin (k + 2)) S) * A) 0 b = A 0 b := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hprod :
        ((((j :: l).map (fun j =>
          transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod :
            SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
          transvection j.succ 0 (d j) *
            ((l.map (fun j =>
              transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod :
                SpecialLinearGroup (Fin (k + 2)) S) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [hprod, Matrix.mul_assoc, transvection_mul_apply_of_ne (ha := (Fin.succ_ne_zero j).symm), ih]

private lemma left_col0_prod_mul_apply_succ {k : ℕ} {S : Type*} [CommRing S]
    (d : Fin (k + 1) → S) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (l : List (Fin (k + 1))) (hl : l.Nodup) (i : Fin (k + 1)) (b : Fin (k + 2)) :
    (((l.map (fun j => transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod :
      Matrix (Fin (k + 2)) (Fin (k + 2)) S) * A) i.succ b =
      A i.succ b + (if i ∈ l then d i * A 0 b else 0) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rcases List.nodup_cons.mp hl with ⟨hj, hl'⟩
    have hprod :
        ((((j :: l).map (fun j =>
          transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod :
            SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
          transvection j.succ 0 (d j) *
            ((l.map (fun j =>
              transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod :
                SpecialLinearGroup (Fin (k + 2)) S) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [hprod, Matrix.mul_assoc]
    by_cases hij : i = j
    · subst hij
      rw [transvection_mul_apply_same, ih hl', left_col0_prod_mul_apply_zero]
      simp [hj]
    · have hsne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      rw [transvection_mul_apply_of_ne (ha := hsne), ih hl']
      simp [hij]

private lemma mul_right_row0_prod_apply_zero {k : ℕ} {S : Type*} [CommRing S]
    (e : Fin (k + 1) → S) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (l : List (Fin (k + 1))) (a : Fin (k + 2)) :
    (A * ((l.map (fun j => transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod :
      Matrix (Fin (k + 2)) (Fin (k + 2)) S)) a 0 = A a 0 := by
  induction l generalizing A with
  | nil => simp
  | cons j l ih =>
    have hprod :
        ((((j :: l).map (fun j =>
          transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod :
            SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
          transvection 0 j.succ (e j) *
            ((l.map (fun j =>
              transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod :
                SpecialLinearGroup (Fin (k + 2)) S) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [hprod, ← Matrix.mul_assoc, ih, mul_transvection_apply_of_ne (hb := (Fin.succ_ne_zero j).symm)]

private lemma mul_right_row0_prod_apply_succ {k : ℕ} {S : Type*} [CommRing S]
    (e : Fin (k + 1) → S) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (l : List (Fin (k + 1))) (hl : l.Nodup) (a : Fin (k + 2)) (i : Fin (k + 1)) :
    (A * ((l.map (fun j => transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod :
      Matrix (Fin (k + 2)) (Fin (k + 2)) S)) a i.succ =
      A a i.succ + (if i ∈ l then e i * A a 0 else 0) := by
  induction l generalizing A with
  | nil => simp
  | cons j l ih =>
    rcases List.nodup_cons.mp hl with ⟨hj, hl'⟩
    have hprod :
        ((((j :: l).map (fun j =>
          transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod :
            SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
          transvection 0 j.succ (e j) *
            ((l.map (fun j =>
              transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod :
                SpecialLinearGroup (Fin (k + 2)) S) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [hprod, ← Matrix.mul_assoc, ih _ hl']
    by_cases hij : i = j
    · subst hij
      rw [mul_transvection_apply_same]
      simp [hj]
    · have hsne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      rw [mul_transvection_apply_of_ne (hb := hsne),
        mul_transvection_apply_of_ne (hb := (Fin.succ_ne_zero j).symm)]
      simp [hij]

private def swapMat {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ) :
    SpecialLinearGroup (Fin (k + 2)) S :=
  let i₁ : Fin (k + 2) := (0 : Fin (k + 1)).succ
  have h01 : (0 : Fin (k + 2)) ≠ i₁ := (Fin.succ_ne_zero 0).symm
  transvectionSL 0 i₁ h01 (v : S) *
    transvectionSL i₁ 0 h01.symm (-((v⁻¹ : Sˣ) : S)) *
    transvectionSL 0 i₁ h01 (v : S)

private lemma swapMat_mem {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ) :
    swapMat (k := k) v ∈ transvectionSubgroup (Fin (k + 2)) S := by
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_ <;> exact transvectionSL_mem _ _ _ _ _ _

private lemma swapMat_apply_zero_row {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ)
    (b : Fin (k + 2)) :
    (swapMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 b =
      if b = (0 : Fin (k + 1)).succ then (v : S) else 0 := by
  let i₁ : Fin (k + 2) := (0 : Fin (k + 1)).succ
  have h01 : (0 : Fin (k + 2)) ≠ i₁ := (Fin.succ_ne_zero 0).symm
  have hcoe : (swapMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
      (transvection (0 : Fin (k + 2)) i₁ (v : S) * transvection i₁ 0 (-((v⁻¹ : Sˣ) : S))) *
        transvection (0 : Fin (k + 2)) i₁ (v : S) := rfl
  rw [hcoe]
  by_cases hb : b = i₁
  · subst hb
    rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]
    simp [transvection, i₁]
  · rw [mul_transvection_apply_of_ne (hb := hb), transvection_mul_apply_same]
    by_cases hb0 : b = 0
    · subst hb0
      simp [transvection, i₁]
    · have hb1 : (1 : Fin (k + 2)) ≠ b := by simpa [i₁] using Ne.symm hb
      have hb1' : b ≠ 1 := hb1.symm
      simp [transvection, Ne.symm hb0, hb1, hb1', i₁]

private lemma swapMat_apply_col_i1 {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ)
    (a : Fin (k + 2)) :
    (swapMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) a (0 : Fin (k + 1)).succ =
      if a = 0 then (v : S) else 0 := by
  let i₁ : Fin (k + 2) := (0 : Fin (k + 1)).succ
  have h01 : (0 : Fin (k + 2)) ≠ i₁ := (Fin.succ_ne_zero 0).symm
  have hcoe : (swapMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
      (transvection (0 : Fin (k + 2)) i₁ (v : S) * transvection i₁ 0 (-((v⁻¹ : Sˣ) : S))) *
        transvection (0 : Fin (k + 2)) i₁ (v : S) := rfl
  rw [hcoe, mul_transvection_apply_same]
  by_cases ha0 : a = 0
  · subst ha0
    rw [transvection_mul_apply_same, transvection_mul_apply_same]
    simp [transvection, i₁]
  · by_cases ha1 : a = i₁
    · subst ha1
      rw [transvection_mul_apply_of_ne (ha := ha0), transvection_mul_apply_of_ne (ha := ha0)]
      simp [transvection, h01, h01.symm]
    · rw [transvection_mul_apply_of_ne (ha := ha0), transvection_mul_apply_of_ne (ha := ha0)]
      simp [transvection, ha0, ha1, Ne.symm ha1]

private lemma swapMat_apply_i1_row {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ)
    (b : Fin (k + 2)) :
    (swapMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (0 : Fin (k + 1)).succ b =
      if b = 0 then -((v⁻¹ : Sˣ) : S) else 0 := by
  let i₁ : Fin (k + 2) := (0 : Fin (k + 1)).succ
  have h01 : (0 : Fin (k + 2)) ≠ i₁ := (Fin.succ_ne_zero 0).symm
  have hcoe : (swapMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
      (transvection (0 : Fin (k + 2)) i₁ (v : S) * transvection i₁ 0 (-((v⁻¹ : Sˣ) : S))) *
        transvection (0 : Fin (k + 2)) i₁ (v : S) := rfl
  rw [hcoe]
  by_cases hb1 : b = i₁
  · subst hb1
    rw [mul_transvection_apply_same, transvection_mul_apply_of_ne (ha := h01.symm),
      transvection_mul_apply_of_ne (ha := h01.symm)]
    simp [transvection, h01, h01.symm]
  · rw [mul_transvection_apply_of_ne (hb := hb1), transvection_mul_apply_of_ne (ha := h01.symm)]
    by_cases hb0 : b = 0
    · subst hb0
      simp [transvection, h01.symm]
    · have hb1' : (1 : Fin (k + 2)) ≠ b := by simpa [i₁] using Ne.symm hb1
      simp [transvection, Ne.symm hb0, hb0, hb1', i₁]

private def diagMat {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ) :
    SpecialLinearGroup (Fin (k + 2)) S :=
  swapMat v * swapMat (-1)

private lemma diagMat_mem {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ) :
    diagMat (k := k) v ∈ transvectionSubgroup (Fin (k + 2)) S :=
  Subgroup.mul_mem _ (swapMat_mem v) (swapMat_mem (-1))

private lemma diagMat_apply_zero_row {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ)
    (b : Fin (k + 2)) :
    (diagMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 b =
      if b = 0 then (v : S) else 0 := by
  change ((swapMat (k := k) (S := S) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) *
    (swapMat (k := k) (S := S) (-1) : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) 0 b = _
  rw [Matrix.mul_apply]
  simp only [swapMat_apply_zero_row]
  rw [Finset.sum_eq_single ((0 : Fin (k + 1)).succ)]
  · rw [if_pos rfl, swapMat_apply_i1_row]
    simp
  · intro c _ hc
    rw [if_neg hc]
    simp
  · intro hc
    exact False.elim (hc (Finset.mem_univ _))

private lemma diagMat_apply_col_zero {k : ℕ} {S : Type*} [CommRing S] (v : Sˣ)
    (a : Fin (k + 2)) :
    (diagMat (k := k) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) a 0 =
      if a = 0 then (v : S) else 0 := by
  have hcol0 : ∀ c : Fin (k + 2),
      (swapMat (k := k) (S := S) (-1) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) c 0 =
        if c = (0 : Fin (k + 1)).succ then 1 else 0 := by
    intro c
    let i₁ : Fin (k + 2) := (0 : Fin (k + 1)).succ
    have h01 : (0 : Fin (k + 2)) ≠ i₁ := (Fin.succ_ne_zero 0).symm
    have hcoe : (swapMat (k := k) (S := S) (-1) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) =
        (transvection (0 : Fin (k + 2)) i₁ ((-1 : Sˣ) : S) *
          transvection i₁ 0 (-((((-1 : Sˣ)⁻¹ : Sˣ) : S)))) *
          transvection (0 : Fin (k + 2)) i₁ ((-1 : Sˣ) : S) := rfl
    rw [hcoe, mul_transvection_apply_of_ne (hb := h01)]
    by_cases hc0 : c = 0
    · subst hc0
      rw [transvection_mul_apply_same]
      simp [transvection, i₁]
    · by_cases hc1 : c = i₁
      · subst hc1
        rw [transvection_mul_apply_of_ne (ha := hc0)]
        simp [transvection, i₁]
      · rw [transvection_mul_apply_of_ne (ha := hc0)]
        have hc1' : c ≠ 1 := by simpa [i₁] using hc1
        simp [transvection, hc0, hc1', Ne.symm hc1]
  change ((swapMat (k := k) (S := S) v : Matrix (Fin (k + 2)) (Fin (k + 2)) S) *
    (swapMat (k := k) (S := S) (-1) : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) a 0 = _
  rw [Matrix.mul_apply]
  simp only [hcol0]
  rw [Finset.sum_eq_single ((0 : Fin (k + 1)).succ)]
  · rw [if_pos rfl, swapMat_apply_col_i1]
    simp
  · intro c _ hc
    rw [if_neg hc]
    simp
  · intro hc
    exact False.elim (hc (Finset.mem_univ _))

private def liftMat {k : ℕ} {S : Type*} [CommRing S] (A : Matrix (Fin (k + 1)) (Fin (k + 1)) S) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) S :=
  fun a b =>
    if ha : a = 0 then (if b = 0 then 1 else 0)
    else if hb : b = 0 then 0
    else A (a.pred ha) (b.pred hb)

private lemma liftMat_one {k : ℕ} {S : Type*} [CommRing S] :
    liftMat (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) S) = 1 := by
  ext a b
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;>
    simp [liftMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

private lemma liftMat_mul {k : ℕ} {S : Type*} [CommRing S]
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) S) :
    liftMat (A * B) = liftMat A * liftMat B := by
  ext a b
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;>
    simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]

private lemma det_liftMat {k : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) S) :
    det (liftMat A) = det A := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : (-1 : S) ^ ((0 : Fin (k + 2)) : ℕ) * liftMat A 0 0 *
      det ((liftMat A).submatrix Fin.succ (0 : Fin (k + 2)).succAbove) = det A := by
    have hsub : (liftMat A).submatrix Fin.succ (0 : Fin (k + 2)).succAbove = A := by
      ext i j
      simp [liftMat, Fin.succ_ne_zero]
    rw [hsub]
    simp [liftMat]
  have hrest : ∑ x : Fin (k + 1), (-1 : S) ^ (x.succ : ℕ) * liftMat A 0 x.succ *
      det ((liftMat A).submatrix Fin.succ x.succ.succAbove) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    simp [liftMat, Fin.succ_ne_zero]
  rw [h0, hrest, add_zero]

private def liftSL {k : ℕ} {S : Type*} [CommRing S] :
    SpecialLinearGroup (Fin (k + 1)) S →* SpecialLinearGroup (Fin (k + 2)) S where
  toFun A := ⟨liftMat A, by rw [det_liftMat, A.prop]⟩
  map_one' := Subtype.ext liftMat_one
  map_mul' A B := Subtype.ext (by
    change liftMat ((A : Matrix (Fin (k + 1)) (Fin (k + 1)) S) *
      (B : Matrix (Fin (k + 1)) (Fin (k + 1)) S)) =
      liftMat (A : Matrix (Fin (k + 1)) (Fin (k + 1)) S) *
      liftMat (B : Matrix (Fin (k + 1)) (Fin (k + 1)) S)
    exact liftMat_mul _ _)

private lemma liftSL_transvection {k : ℕ} {S : Type*} [CommRing S]
    (i j : Fin (k + 1)) (hij : i ≠ j) (c : S) :
    liftSL (transvectionSL i j hij c) =
      transvectionSL i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)) c := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change liftMat (transvection i j c) a b = transvection i.succ j.succ c a b
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩ <;>
    simp [liftMat, transvection, Matrix.one_apply, Matrix.single_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

private lemma liftSL_mem_transvectionSubgroup {k : ℕ} {S : Type*} [CommRing S]
    {A : SpecialLinearGroup (Fin (k + 1)) S}
    (hA : A ∈ transvectionSubgroup (Fin (k + 1)) S) :
    liftSL A ∈ transvectionSubgroup (Fin (k + 2)) S := by
  have hle : transvectionSubgroup (Fin (k + 1)) S ≤
      (transvectionSubgroup (Fin (k + 2)) S).comap liftSL := by
    rw [transvectionSubgroup, Subgroup.closure_le]
    rintro T ⟨i, j, hij, c, rfl⟩
    change liftSL (transvectionSL i j hij c) ∈ transvectionSubgroup (Fin (k + 2)) S
    rw [liftSL_transvection]
    exact transvectionSL_mem _ _ _ _ _ _
  exact hle hA

private lemma semilocal_pivot_unit {k : ℕ} {S : Type*} [CommRing S]
    [Finite (MaximalSpectrum S)] (M : SpecialLinearGroup (Fin (k + 2)) S) :
    ∃ c : Fin (k + 1) → S, IsUnit ((M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 +
      ∑ j : Fin (k + 1), c j * (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0) := by
  classical
  have hcol : ∀ m : MaximalSpectrum S,
      ∃ i : Fin (k + 2), (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i 0 ∉ m.asIdeal := by
    intro m
    by_contra! h
    have h1 : (1 : S) = ∑ i : Fin (k + 2),
        ((M⁻¹ : SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 i *
          (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i 0 := by
      have hm : ((M⁻¹ : SpecialLinearGroup (Fin (k + 2)) S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S) *
          (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) = 1 :=
        congr_arg Subtype.val (inv_mul_cancel M)
      simpa [Matrix.mul_apply] using (congr_fun₂ hm 0 0).symm
    have hm1 : (1 : S) ∈ m.asIdeal := by
      rw [h1]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h i)
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one m.asIdeal).mpr hm1)
  let target : MaximalSpectrum S → Fin (k + 1) → S := fun m =>
    if h0 : (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 ∈ m.asIdeal then
      let j₀ : Fin (k + 1) := Classical.choose <| by
        obtain ⟨i, hi⟩ := hcol m
        refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
        intro h0'
        exact False.elim (h0' h0)
      fun j => if j = j₀ then 1 else 0
    else
      fun _ => 0
  have hcrt : ∀ j : Fin (k + 1), ∃ cj : S, ∀ m : MaximalSpectrum S,
      cj - target m j ∈ m.asIdeal := fun j =>
    Ideal.exists_forall_sub_mem_ideal
      (fun _ _ h => MaximalSpectrum.isCoprime_of_ne h) (fun m => target m j)
  choose c hc using hcrt
  refine ⟨c, ?_⟩
  set u : S := (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 +
    ∑ j : Fin (k + 1), c j * (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0
  have hnot : ∀ m : MaximalSpectrum S, u ∉ m.asIdeal := by
    intro m hm
    have hdiff : u - ((M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 +
        ∑ j : Fin (k + 1), target m j * (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0) ∈
        m.asIdeal := by
      have : u - ((M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 +
          ∑ j : Fin (k + 1), target m j * (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0) =
          ∑ j : Fin (k + 1), (c j - target m j) *
            (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0 := by
        simp only [u, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_mul]
      rw [this]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hc j m)
    have hbase : (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 +
        ∑ j : Fin (k + 1), target m j * (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0 ∈
        m.asIdeal := by
      simpa using m.asIdeal.sub_mem hm hdiff
    by_cases h0 : (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 ∈ m.asIdeal
    · have hex : ∃ j : Fin (k + 1),
          (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0 ∉ m.asIdeal := by
        obtain ⟨i, hi⟩ := hcol m
        refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
        intro h0'
        exact False.elim (h0' h0)
      let j₀ := Classical.choose hex
      have hj₀ : (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j₀.succ 0 ∉ m.asIdeal :=
        Classical.choose_spec hex
      have ht : ∀ j : Fin (k + 1), target m j = if j = j₀ then 1 else 0 := fun j => by
        dsimp [target]
        rw [dif_pos h0]
      simp_rw [ht] at hbase
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        at hbase
      exact hj₀ (by simpa using m.asIdeal.sub_mem hbase h0)
    · have ht : ∀ j : Fin (k + 1), target m j = 0 := fun j => by
        dsimp [target]
        rw [dif_neg h0]
      simp_rw [ht] at hbase
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at hbase
      exact h0 hbase
  by_contra hu
  have htop : Ideal.span {u} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {u}) htop
  exact hnot ⟨m, hm⟩ (hle (Ideal.mem_span_singleton_self u))

private theorem sl_mem_transvectionSubgroup {S : Type*} [CommRing S]
    [Finite (MaximalSpectrum S)] :
    ∀ (n : ℕ) (M : SpecialLinearGroup (Fin n) S), M ∈ transvectionSubgroup (Fin n) S := by
  intro n
  induction n with
  | zero =>
    intro M
    rw [Subsingleton.elim M 1]
    exact Subgroup.one_mem _
  | succ n ih =>
    cases n with
    | zero =>
      intro M
      rw [@Subsingleton.elim _ (@SpecialLinearGroup.subsingleton_of_subsingleton _ _ _ _ _
        (inferInstanceAs (Subsingleton (Fin 1)))) M 1]
      exact Subgroup.one_mem _
    | succ k =>
      intro M
      let G := transvectionSubgroup (Fin (k + 2)) S
      obtain ⟨c, hu⟩ := semilocal_pivot_unit M
      obtain ⟨u, hu_eq⟩ := hu
      let L₁ : SpecialLinearGroup (Fin (k + 2)) S :=
        ((List.finRange (k + 1)).map (fun j =>
          transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (c j))).prod
      have hL₁ : L₁ ∈ G := left_row0_prod_mem c _
      let M₁ : SpecialLinearGroup (Fin (k + 2)) S := L₁ * M
      have hM₁00 : (M₁ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 = u := by
        have h := left_row0_prod_mul_apply_zero c (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
          (List.finRange (k + 1)) (List.nodup_finRange (k + 1)) 0
        simp only [List.toFinset_finRange] at h
        simpa [M₁, L₁, ← hu_eq] using h
      let d : Fin (k + 1) → S := fun j =>
        -(M₁ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) j.succ 0 * ((u⁻¹ : Sˣ) : S)
      let L₂ : SpecialLinearGroup (Fin (k + 2)) S :=
        ((List.finRange (k + 1)).map (fun j =>
          transvectionSL j.succ (0 : Fin (k + 2)) (Fin.succ_ne_zero j) (d j))).prod
      have hL₂ : L₂ ∈ G := left_col0_prod_mem d _
      let M₂ : SpecialLinearGroup (Fin (k + 2)) S := L₂ * M₁
      have hM₂00 : (M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 = u := by
        have h := left_col0_prod_mul_apply_zero d (M₁ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
          (List.finRange (k + 1)) 0
        simpa [M₂, L₂, hM₁00] using h
      have hM₂s0 : ∀ i : Fin (k + 1),
          (M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ 0 = 0 := by
        intro i
        have h := left_col0_prod_mul_apply_succ d (M₁ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
          (List.finRange (k + 1)) (List.nodup_finRange (k + 1)) i 0
        simp only [List.mem_finRange, ↓reduceIte] at h
        change (M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ 0 = _ at h
        rw [h, hM₁00]
        simp [d, mul_assoc]
      let e : Fin (k + 1) → S := fun j =>
        -(M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 j.succ * ((u⁻¹ : Sˣ) : S)
      let R₁ : SpecialLinearGroup (Fin (k + 2)) S :=
        ((List.finRange (k + 1)).map (fun j =>
          transvectionSL (0 : Fin (k + 2)) j.succ (Fin.succ_ne_zero j).symm (e j))).prod
      have hR₁ : R₁ ∈ G := left_row0_prod_mem e _
      let M₃ : SpecialLinearGroup (Fin (k + 2)) S := M₂ * R₁
      have hM₃00 : (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 = u := by
        have h := mul_right_row0_prod_apply_zero e (M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
          (List.finRange (k + 1)) 0
        simpa [M₃, R₁, hM₂00] using h
      have hM₃s0 : ∀ i : Fin (k + 1),
          (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ 0 = 0 := by
        intro i
        have h := mul_right_row0_prod_apply_zero e (M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
          (List.finRange (k + 1)) i.succ
        simpa [M₃, R₁, hM₂s0 i] using h
      have hM₃0s : ∀ i : Fin (k + 1),
          (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 i.succ = 0 := by
        intro i
        have h := mul_right_row0_prod_apply_succ e (M₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
          (List.finRange (k + 1)) (List.nodup_finRange (k + 1)) 0 i
        simp only [List.mem_finRange, ↓reduceIte] at h
        change (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 i.succ = _ at h
        rw [h, hM₂00]
        simp [e, mul_assoc]
      let D : SpecialLinearGroup (Fin (k + 2)) S := diagMat u⁻¹
      have hD : D ∈ G := diagMat_mem u⁻¹
      let M₄ : SpecialLinearGroup (Fin (k + 2)) S := D * M₃
      have hM₄00 : (M₄ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 0 = 1 := by
        change ((D : Matrix (Fin (k + 2)) (Fin (k + 2)) S) *
          (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) 0 0 = 1
        rw [Matrix.mul_apply]
        simp only [D, diagMat_apply_zero_row]
        rw [Finset.sum_eq_single 0]
        · simp [hM₃00]
        · intro c _ hc; simp [hc]
        · intro hc; exact False.elim (hc (Finset.mem_univ _))
      have hM₄0s : ∀ j : Fin (k + 1),
          (M₄ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) 0 j.succ = 0 := by
        intro j
        change ((D : Matrix (Fin (k + 2)) (Fin (k + 2)) S) *
          (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) 0 j.succ = 0
        rw [Matrix.mul_apply]
        simp only [D, diagMat_apply_zero_row]
        rw [Finset.sum_eq_single 0]
        · simp [hM₃0s j]
        · intro c _ hc; simp [hc]
        · intro hc; exact False.elim (hc (Finset.mem_univ _))
      have hM₄s0 : ∀ i : Fin (k + 1),
          (M₄ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ 0 = 0 := by
        intro i
        change ((D : Matrix (Fin (k + 2)) (Fin (k + 2)) S) *
          (M₃ : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) i.succ 0 = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero ?_
        intro c _
        refine Fin.cases ?_ ?_ c
        · simp [D, diagMat_apply_col_zero, Fin.succ_ne_zero]
        · intro j
          simp [hM₃s0 j]
      let Nmat : Matrix (Fin (k + 1)) (Fin (k + 1)) S :=
        fun i j => (M₄ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ j.succ
      have hM₄_eq : M₄ = liftSL ⟨Nmat, by
          have h1 : (M₄ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) = liftMat Nmat := by
            ext a b
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;>
              simp [liftMat, Nmat, hM₄00, hM₄0s, hM₄s0, Fin.succ_ne_zero]
          have hdet := M₄.prop
          rw [h1, det_liftMat] at hdet
          exact hdet⟩ := by
        refine Subtype.ext (Matrix.ext fun a b => ?_)
        change (M₄ : Matrix (Fin (k + 2)) (Fin (k + 2)) S) a b = liftMat Nmat a b
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;>
          simp [liftMat, Nmat, hM₄00, hM₄0s, hM₄s0, Fin.succ_ne_zero]
      have hM₄_mem : M₄ ∈ G := by
        rw [hM₄_eq]
        exact liftSL_mem_transvectionSubgroup (ih _)
      have hM_eq : M = L₁⁻¹ * L₂⁻¹ * D⁻¹ * M₄ * R₁⁻¹ := by
        simp only [M₄, M₃, M₂, M₁]
        group
      rw [hM_eq]
      exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem hL₁) (G.inv_mem hL₂))
        (G.inv_mem hD)) hM₄_mem) (G.inv_mem hR₁)

private lemma clause1 (R : Type*) [CommRing R] (I : Ideal R) (n : ℕ)
    (hfin : Finite (MaximalSpectrum (R ⧸ I))) :
    OMA.S_mo_242870.ReductionSurjective R I n :=
  surjective_sl_map_of_transvections n Ideal.Quotient.mk_surjective
    (sl_mem_transvectionSubgroup n)

private lemma finite_maxspec_quot_of_dedekind {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) : Finite (MaximalSpectrum (R ⧸ I)) := by
  let φ : MaximalSpectrum (R ⧸ I) →
      { p : Ideal R // p ∈ UniqueFactorizationMonoid.normalizedFactors I } := fun m =>
    ⟨m.asIdeal.comap (Ideal.Quotient.mk I), by
      have hmax : (m.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      refine (Ideal.mem_normalizedFactors_iff hI).mpr ⟨hmax.isPrime, ?_⟩
      intro x hx
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]⟩
  have hφ : Function.Injective φ := by
    intro m₁ m₂ h
    have h' : m₁.asIdeal.comap (Ideal.Quotient.mk I) = m₂.asIdeal.comap (Ideal.Quotient.mk I) :=
      congr_arg Subtype.val h
    exact MaximalSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h')
  have : Finite { p : Ideal R // p ∈ UniqueFactorizationMonoid.normalizedFactors I } :=
    Set.Finite.to_subtype (UniqueFactorizationMonoid.normalizedFactors I).finite_toSet
  exact Finite.of_injective φ hφ

private lemma finite_maxspec_quot_of_subring_integral {O : Type*} [CommRing O] [IsDedekindDomain O]
    (R : Subring O) [Algebra.IsIntegral R O] {I : Ideal R} (hI : I ≠ ⊥) :
    Finite (MaximalSpectrum (R ⧸ I)) := by
  let J : Ideal O := I.map (algebraMap R O)
  have hJ : J ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro hJbot
    have hmem : algebraMap R O x ∈ J := Ideal.mem_map_of_mem (algebraMap R O) hxI
    rw [hJbot, Ideal.mem_bot] at hmem
    exact hx0 (Subtype.ext hmem)
  have hex : ∀ m : MaximalSpectrum (R ⧸ I),
      ∃ Q : Ideal O, Q.IsMaximal ∧ Q.comap (algebraMap R O) = m.asIdeal.comap (Ideal.Quotient.mk I) := by
    intro m
    have hmax : (m.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hker : RingHom.ker (algebraMap R O) ≤ m.asIdeal.comap (Ideal.Quotient.mk I) := by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hx0 : x = 0 := Subtype.ext hx
      rw [hx0]
      exact Ideal.zero_mem _
    exact Ideal.exists_ideal_over_maximal_of_isIntegral (m.asIdeal.comap (Ideal.Quotient.mk I)) hker
  let φ : MaximalSpectrum (R ⧸ I) →
      { Q : Ideal O // Q ∈ UniqueFactorizationMonoid.normalizedFactors J } := fun m =>
    let Q := Classical.choose (hex m)
    have hQ := Classical.choose_spec (hex m)
    ⟨Q, by
      refine (Ideal.mem_normalizedFactors_iff hJ).mpr ⟨hQ.1.isPrime, ?_⟩
      rw [Ideal.map_le_iff_le_comap, hQ.2]
      intro x hx
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]⟩
  have hφ : Function.Injective φ := by
    intro m₁ m₂ h
    have hQ : Classical.choose (hex m₁) = Classical.choose (hex m₂) := congr_arg Subtype.val h
    have hm : m₁.asIdeal.comap (Ideal.Quotient.mk I) = m₂.asIdeal.comap (Ideal.Quotient.mk I) := by
      rw [← (Classical.choose_spec (hex m₁)).2, ← (Classical.choose_spec (hex m₂)).2, hQ]
    exact MaximalSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective hm)
  have : Finite { Q : Ideal O // Q ∈ UniqueFactorizationMonoid.normalizedFactors J } :=
    Set.Finite.to_subtype (UniqueFactorizationMonoid.normalizedFactors J).finite_toSet
  exact Finite.of_injective φ hφ

end OMA.S_mo_242870_Proof

theorem OMA.solution : type_of% @OMA.S_mo_242870.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_242870_Proof.clause1
  · intro R _ _ I n
    by_cases hI : I = ⊥
    · subst hI
      exact OMA.S_mo_242870_Proof.surjective_sl_map_of_bijective n
        ⟨(RingHom.injective_iff_ker_eq_bot _).mpr Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
    · exact OMA.S_mo_242870_Proof.clause1 R I n
        (OMA.S_mo_242870_Proof.finite_maxspec_quot_of_dedekind hI)
  · intro O _ _ R _ I n
    by_cases hI : I = ⊥
    · subst hI
      exact OMA.S_mo_242870_Proof.surjective_sl_map_of_bijective n
        ⟨(RingHom.injective_iff_ker_eq_bot _).mpr Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
    · exact OMA.S_mo_242870_Proof.clause1 R I n
        (OMA.S_mo_242870_Proof.finite_maxspec_quot_of_subring_integral R hI)
