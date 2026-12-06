import OMAStatements.S_mo_507979
import Mathlib

open Matrix Matrix.SpecialLinearGroup

theorem st_comm {S : Type} [CommRing S] {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (x y : S) :
    SpecialLinearGroup.transvection hab x * SpecialLinearGroup.transvection hbc y *
      SpecialLinearGroup.transvection hab (-x) * SpecialLinearGroup.transvection hbc (-y) =
      SpecialLinearGroup.transvection hac (x * y) := by
  apply Subtype.ext
  show Matrix.transvection a b x * Matrix.transvection b c y * Matrix.transvection a b (-x) *
    Matrix.transvection b c (-y) = Matrix.transvection a c (x * y)
  simp only [Matrix.transvection]
  set A := single a b x
  set B := single b c y
  set C := single a c (x * y)
  have hA' : single a b (-x) = -A := by
    ext p q; simp only [A, single_apply, Matrix.neg_apply]; split_ifs <;> simp
  have hB' : single b c (-y) = -B := by
    ext p q; simp only [B, single_apply, Matrix.neg_apply]; split_ifs <;> simp
  rw [hA', hB']
  have hAA : A * A = 0 := by simp only [A]; exact single_mul_single_of_ne x a b a hab.symm x
  have hAB : A * B = C := by simp only [A, B, C]; exact single_mul_single_same x a b c y
  have hAC : A * C = 0 := by
    simp only [A, C]; exact single_mul_single_of_ne x a b a hab.symm (x * y)
  have hBA : B * A = 0 := by simp only [A, B]; exact single_mul_single_of_ne y b c a hac.symm x
  have hBB : B * B = 0 := by simp only [B]; exact single_mul_single_of_ne y b c b hbc.symm y
  have hBC : B * C = 0 := by
    simp only [B, C]; exact single_mul_single_of_ne y b c a hac.symm (x * y)
  have hCA : C * A = 0 := by simp only [A, C]; exact single_mul_single_of_ne (x * y) a c a hac.symm x
  have hCB : C * B = 0 := by simp only [B, C]; exact single_mul_single_of_ne (x * y) a c b hbc.symm y
  simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, mul_assoc, hAA, hAB, hAC, hBA,
    hBB, hBC, hCA, hCB, mul_zero, zero_mul, neg_zero, add_zero, zero_add]
  abel

theorem st_inv {S : Type} [CommRing S] {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : S) :
    (SpecialLinearGroup.transvection hab x)⁻¹ = SpecialLinearGroup.transvection hab (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  show Matrix.transvection a b x * Matrix.transvection a b (-x) = 1
  rw [transvection_mul_transvection_same _ _ hab, add_neg_cancel, transvection_zero]

theorem st_all {R : Type} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (N : Subgroup (SpecialLinearGroup (Fin n) (R × ZMod 2))) (hN : N.Normal)
    (h01 : ∀ h : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩,
      SpecialLinearGroup.transvection h ((0 : R), (1 : ZMod 2)) ∈ N) :
    ∀ (p q : Fin n) (hpq : p ≠ q),
      SpecialLinearGroup.transvection hpq ((0 : R), (1 : ZMod 2)) ∈ N := by
  set z0 : Fin n := ⟨0, by omega⟩
  set z1 : Fin n := ⟨1, by omega⟩
  set u : R × ZMod 2 := ((0 : R), (1 : ZMod 2))
  have h01' : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  -- commutator closure facts
  have comm1 : ∀ a ∈ N, ∀ g, a * g * a⁻¹ * g⁻¹ ∈ N := by
    intro a ha g
    rw [mul_assoc, mul_assoc]
    refine N.mul_mem ha ?_
    rw [← mul_assoc]
    exact hN.conj_mem _ (N.inv_mem ha) g
  have comm2 : ∀ a ∈ N, ∀ g, g * a * g⁻¹ * a⁻¹ ∈ N := by
    intro a ha g
    exact N.mul_mem (hN.conj_mem _ ha g) (N.inv_mem ha)
  -- step A: T(0,k,u)
  have stepA : ∀ (k : Fin n) (h : z0 ≠ k), SpecialLinearGroup.transvection h u ∈ N := by
    intro k h
    by_cases hk : k = z1
    · subst hk; exact h01 h
    · have h1k : z1 ≠ k := fun e => hk e.symm
      have := comm1 _ (h01 h01') (SpecialLinearGroup.transvection h1k (1 : R × ZMod 2))
      rw [st_inv, st_inv, st_comm h01' h1k h, mul_one] at this
      exact this
  -- step B: T(p,q,u) with p ≠ 0, q ≠ 0
  have stepB : ∀ (p q : Fin n) (hp : p ≠ z0) (hq : z0 ≠ q) (h : p ≠ q),
      SpecialLinearGroup.transvection h u ∈ N := by
    intro p q hp hq h
    have := comm2 _ (stepA q hq) (SpecialLinearGroup.transvection hp (1 : R × ZMod 2))
    rw [st_inv, st_inv, st_comm hp hq h, one_mul] at this
    exact this
  intro p q hpq
  by_cases hp : p = z0
  · subst hp; exact stepA q hpq
  · by_cases hq : q = z0
    · subst hq
      -- choose r ∉ {0, p}
      obtain ⟨r, hr0, hrp⟩ : ∃ r : Fin n, z0 ≠ r ∧ p ≠ r := by
        by_cases hp1 : p = z1
        · refine ⟨⟨2, by omega⟩, by simp [z0, Fin.ext_iff], ?_⟩
          rw [hp1]; simp [z1, Fin.ext_iff]
        · exact ⟨z1, h01', hp1⟩
      have hr0' : r ≠ z0 := fun e => hr0 e.symm
      have := comm1 _ (stepB p r hp hr0 hrp) (SpecialLinearGroup.transvection hr0' (1 : R × ZMod 2))
      rw [st_inv, st_inv, st_comm hrp hr0' hpq, mul_one] at this
      exact this
    · exact stepB p q hp (fun e => hq e.symm) hpq

noncomputable def stLift {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (R × ZMod 2) :=
  Matrix.of fun p q => ((1 : Matrix (Fin n) (Fin n) R) p q, M p q)

theorem stLift_mul {R : Type} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (stLift (R := R) (A * B)) = stLift A * stLift B := by
  ext p q
  · simp [stLift, Matrix.mul_apply, Prod.fst_sum, Matrix.one_apply]
  · simp [stLift, Matrix.mul_apply, Prod.snd_sum]

theorem stLift_one {R : Type} [CommRing R] {n : ℕ} :
    stLift (R := R) (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext p q <;> by_cases h : p = q <;> simp [stLift, Matrix.one_apply, h]

theorem stLift_tr {R : Type} [CommRing R] {n : ℕ} (p q : Fin n) :
    stLift (R := R) (Matrix.transvection p q (1 : ZMod 2)) =
      Matrix.transvection p q ((0 : R), (1 : ZMod 2)) := by
  ext a b <;> simp [stLift, Matrix.transvection, Matrix.one_apply, single_apply] <;> split_ifs <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  intro R _ n hn i j t
  set N := Subgroup.normalClosure ({t} : Set (SpecialLinearGroup (Fin n) (R × ZMod 2)))
  have hNn : N.Normal := Subgroup.normalClosure_normal
  have htN : t ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton t)
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hall := st_all hn N hNn (fun h => by
      have : SpecialLinearGroup.transvection h ((0 : R), (1 : ZMod 2)) = t := rfl
      rw [this]; exact htN)
    set g2 := SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) g
    have hg_eq : (g : Matrix (Fin n) (Fin n) (R × ZMod 2)) = stLift (g2 : Matrix _ _ (ZMod 2)) := by
      ext p q
      · have := congrArg (fun m : SpecialLinearGroup (Fin n) R => (m : Matrix _ _ R) p q) hg
        simpa [stLift] using this
      · simp [stLift, g2]
    let P : Matrix (Fin n) (Fin n) (ZMod 2) → Prop := fun M => ∃ h ∈ N,
      ((h : SpecialLinearGroup (Fin n) (R × ZMod 2)) : Matrix (Fin n) (Fin n) (R × ZMod 2)) =
        stLift (R := R) M
    have hP : P g2 := by
      apply diagonal_transvection_induction P (g2 : Matrix _ _ (ZMod 2))
      · intro D hD
        rw [g2.2, det_diagonal] at hD
        have hD1 : diagonal D = 1 := by
          have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          ext p q
          by_cases hpq : p = q
          · subst hpq
            simp only [diagonal_apply_eq, one_apply_eq]
            apply h1
            intro h0
            rw [Finset.prod_eq_zero (Finset.mem_univ p) h0] at hD
            exact zero_ne_one hD
          · simp [diagonal_apply_ne _ hpq, one_apply_ne hpq]
        exact ⟨1, N.one_mem, by rw [hD1, stLift_one]; rfl⟩
      · intro τ
        have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hc τ.c with h0 | h1
        · refine ⟨1, N.one_mem, ?_⟩
          rw [TransvectionStruct.toMatrix, h0, transvection_zero, stLift_one]; rfl
        · refine ⟨_, hall τ.i τ.j τ.hij, ?_⟩
          rw [TransvectionStruct.toMatrix, h1, stLift_tr]
          rfl
      · rintro A B ⟨hA, hAN, eA⟩ ⟨hB, hBN, eB⟩
        exact ⟨hA * hB, N.mul_mem hAN hBN, by rw [Matrix.SpecialLinearGroup.coe_mul, eA, eB, stLift_mul]⟩
    obtain ⟨h, hN, he⟩ := hP
    have : h = g := Subtype.ext (he.trans hg_eq.symm)
    rw [← this]; exact hN
  · apply Subgroup.normalClosure_le_normal
    rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext p q
    simp [t, SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.one_apply,
      single_apply]
    split_ifs <;> simp_all
