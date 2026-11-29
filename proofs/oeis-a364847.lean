import OMAStatements.S_oeis_a364847
import Mathlib

namespace OMA.A364847Proof

open OMA.S_oeis_a364847
open Matrix

private lemma mem_orbitOf_self (n : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    A ∈ orbitOf n A :=
  ⟨1, by simp⟩

private lemma orbitOf_eq_iff (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    orbitOf n A = orbitOf n B ↔ B ∈ orbitOf n A := by
  constructor
  · intro h
    rw [h]
    exact mem_orbitOf_self n B
  · rintro ⟨P, rfl⟩
    ext X
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨P⁻¹ * Q, ?_⟩
      simp [mul_assoc]
    · rintro ⟨Q, rfl⟩
      refine ⟨P * Q, ?_⟩
      simp [mul_assoc]

private lemma orbitOf_det (n : ℕ) {A B : Matrix (Fin 2) (Fin 2) (ZMod n)}
    (hB : B ∈ orbitOf n A) : B.det = A.det := by
  rcases hB with ⟨P, rfl⟩
  have hinv : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :
      Matrix (Fin 2) (Fin 2) (ZMod n)) *
      (P : Matrix (Fin 2) (Fin 2) (ZMod n)) = 1 := by
    norm_cast
    simp
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hinv, Matrix.det_one,
    one_mul]

private lemma s_one : s 1 = 1 := by
  unfold s
  have huniv : {x : ZMod 1 | x ^ 2 = 1} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv, Set.ncard_univ, Nat.card_zmod]

private lemma a_one : a 1 = 1 := by
  unfold a
  have huniv : {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 1)) |
      ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 1), A.det = 1 ∧ S = orbitOf 1 A} = {Set.univ} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, _, rfl⟩
      ext B
      simp only [Set.mem_univ, iff_true]
      exact ⟨1, Subsingleton.elim _ _⟩
    · intro hS
      refine ⟨1, Matrix.det_one, ?_⟩
      rw [hS]
      ext B
      simp only [Set.mem_univ]
      exact ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => trivial⟩
  rw [huniv, Set.ncard_singleton]

private lemma s_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : s (m * n) = s m * s n := by
  unfold s
  let e := ZMod.chineseRemainder h
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun x _ => ((e x).1, (e x).2)) ?_ ?_ ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    have hsq : e (x ^ 2) = e 1 := by rw [hx]
    rw [map_pow, map_one] at hsq
    exact ⟨congrArg Prod.fst hsq, congrArg Prod.snd hsq⟩
  · intro x y _ _ hxy
    apply e.injective
    exact Prod.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂
    refine ⟨e.symm (x₁, x₂), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      apply e.injective
      rw [map_pow, map_one, RingEquiv.apply_symm_apply]
      exact Prod.ext hx₁ hx₂
    · simp

private noncomputable def matProdEquiv {m n : ℕ} (h : m.Coprime n) :
    Matrix (Fin 2) (Fin 2) (ZMod (m * n)) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod m) × Matrix (Fin 2) (Fin 2) (ZMod n) :=
  let e := ZMod.chineseRemainder h
  { toFun := fun A => (A.map (RingHom.fst _ _ |>.comp e.toRingHom),
      A.map (RingHom.snd _ _ |>.comp e.toRingHom))
    invFun := fun P => Matrix.of fun i j => e.symm (P.1 i j, P.2 i j)
    left_inv := fun A => by ext i j; simp
    right_inv := fun P => by ext i j <;> simp
    map_mul' := fun A B => by ext i j <;> simp [Matrix.mul_apply, map_mul]
    map_add' := fun A B => by ext i j <;> simp }

private lemma matProdEquiv_det_iff {m n : ℕ} (h : m.Coprime n)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (m * n))) :
    A.det = 1 ↔ (matProdEquiv h A).1.det = 1 ∧ (matProdEquiv h A).2.det = 1 := by
  let e := ZMod.chineseRemainder h
  have h1 : (matProdEquiv h A).1.det = (e A.det).1 :=
    ((RingHom.fst (ZMod m) (ZMod n) |>.comp e.toRingHom).map_det A).symm
  have h2 : (matProdEquiv h A).2.det = (e A.det).2 :=
    ((RingHom.snd (ZMod m) (ZMod n) |>.comp e.toRingHom).map_det A).symm
  rw [h1, h2]
  constructor
  · intro hd
    rw [hd, map_one]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hd1, hd2⟩
    apply e.injective
    rw [map_one]
    exact Prod.ext hd1 hd2

private lemma matProdEquiv_orbit {m n : ℕ} (h : m.Coprime n)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (m * n))) :
    matProdEquiv h '' orbitOf (m * n) A =
      orbitOf m (matProdEquiv h A).1 ×ˢ orbitOf n (matProdEquiv h A).2 := by
  let me := matProdEquiv h
  let u := (Units.mapEquiv me.toMulEquiv).trans MulEquiv.prodUnits
  ext ⟨B₁, B₂⟩
  simp only [Set.mem_image, Set.mem_prod, orbitOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, ⟨P, rfl⟩, hB⟩
    have hP1 : ((u P).1 : Matrix (Fin 2) (Fin 2) (ZMod m)) = (me P).1 := rfl
    have hP2 : ((u P).2 : Matrix (Fin 2) (Fin 2) (ZMod n)) = (me P).2 := rfl
    have hi1 : (((u P).1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :
        Matrix (Fin 2) (Fin 2) (ZMod m)) =
        (me ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
          Matrix (Fin 2) (Fin 2) (ZMod (m * n)))).1 := rfl
    have hi2 : (((u P).2⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) =
        (me ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
          Matrix (Fin 2) (Fin 2) (ZMod (m * n)))).2 := rfl
    have hm1 : (me (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n))) * A *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n))))).1 =
        ((u P).1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) * (me A).1 * (u P).1 := by
      simp [me, map_mul, hP1, hi1]
    have hm2 : (me (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n))) * A *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n))))).2 =
        ((u P).2⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) * (me A).2 * (u P).2 := by
      simp [me, map_mul, hP2, hi2]
    rw [hB] at hm1 hm2
    exact ⟨⟨(u P).1, hm1⟩, ⟨(u P).2, hm2⟩⟩
  · rintro ⟨⟨P₁, hB₁⟩, ⟨P₂, hB₂⟩⟩
    let P := u.symm (P₁, P₂)
    refine ⟨((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n))) * A * (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n))),
      ⟨P, rfl⟩, ?_⟩
    have hP1 : (me (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n)))).1 = P₁ :=
      congrArg Units.val (congrArg Prod.fst (u.apply_symm_apply (P₁, P₂)))
    have hP2 : (me (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n)))).2 = P₂ :=
      congrArg Units.val (congrArg Prod.snd (u.apply_symm_apply (P₁, P₂)))
    have hi1 : (me ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n)))).1 =
        (P₁⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :=
      congrArg Units.val (congrArg (fun x => (x⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)))
        (congrArg Prod.fst (u.apply_symm_apply (P₁, P₂))))
    have hi2 : (me ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n)))).2 =
        (P₂⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :=
      congrArg Units.val (congrArg (fun x => (x⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)))
        (congrArg Prod.snd (u.apply_symm_apply (P₁, P₂))))
    have hmul1 : (me (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n))) * A *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n))))).1 = B₁ := by
      rw [map_mul, map_mul]
      dsimp only [Prod.fst_mul]
      rw [hi1, hP1, ← hB₁]
    have hmul2 : (me (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (m * n))) * A *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (m * n))))).2 = B₂ := by
      rw [map_mul, map_mul]
      dsimp only [Prod.snd_mul]
      rw [hi2, hP2, ← hB₂]
    exact Prod.ext hmul1 hmul2

private lemma a_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  unfold a
  rw [← Set.ncard_prod]
  let me := matProdEquiv h
  refine Set.ncard_congr
    (fun S _ => (Prod.fst '' (me '' S), Prod.snd '' (me '' S))) ?_ ?_ ?_
  · rintro S ⟨A, hA, rfl⟩
    have him := matProdEquiv_orbit h A
    have hne1 : (orbitOf m (me A).1).Nonempty := ⟨(me A).1, mem_orbitOf_self m _⟩
    have hne2 : (orbitOf n (me A).2).Nonempty := ⟨(me A).2, mem_orbitOf_self n _⟩
    rw [him, Set.fst_image_prod _ hne2, Set.snd_image_prod hne1 _]
    have hdet := (matProdEquiv_det_iff h A).1 hA
    exact ⟨⟨(me A).1, hdet.1, rfl⟩, ⟨(me A).2, hdet.2, rfl⟩⟩
  · rintro S₁ S₂ ⟨A₁, _, rfl⟩ ⟨A₂, _, rfl⟩ hEq
    have h1 : Prod.fst '' (me '' orbitOf (m * n) A₁) =
        Prod.fst '' (me '' orbitOf (m * n) A₂) := congrArg Prod.fst hEq
    have h2 : Prod.snd '' (me '' orbitOf (m * n) A₁) =
        Prod.snd '' (me '' orbitOf (m * n) A₂) := congrArg Prod.snd hEq
    have hne11 : (orbitOf m (me A₁).1).Nonempty := ⟨(me A₁).1, mem_orbitOf_self m _⟩
    have hne12 : (orbitOf n (me A₁).2).Nonempty := ⟨(me A₁).2, mem_orbitOf_self n _⟩
    have hne21 : (orbitOf m (me A₂).1).Nonempty := ⟨(me A₂).1, mem_orbitOf_self m _⟩
    have hne22 : (orbitOf n (me A₂).2).Nonempty := ⟨(me A₂).2, mem_orbitOf_self n _⟩
    rw [matProdEquiv_orbit h A₁, Set.fst_image_prod _ hne12] at h1
    rw [matProdEquiv_orbit h A₂, Set.fst_image_prod _ hne22] at h1
    rw [matProdEquiv_orbit h A₁, Set.snd_image_prod hne11 _] at h2
    rw [matProdEquiv_orbit h A₂, Set.snd_image_prod hne21 _] at h2
    have him_eq : me '' orbitOf (m * n) A₁ = me '' orbitOf (m * n) A₂ := by
      rw [matProdEquiv_orbit h A₁, matProdEquiv_orbit h A₂, h1, h2]
    exact me.injective.image_injective him_eq
  · rintro ⟨S₁, S₂⟩ ⟨⟨A₁, hA₁, rfl⟩, ⟨A₂, hA₂, rfl⟩⟩
    let A := me.symm (A₁, A₂)
    have hmeA : me A = (A₁, A₂) := me.apply_symm_apply (A₁, A₂)
    have hdet : A.det = 1 := (matProdEquiv_det_iff h A).2 (by rw [hmeA]; exact ⟨hA₁, hA₂⟩)
    refine ⟨orbitOf (m * n) A, ⟨A, hdet, rfl⟩, ?_⟩
    have hne1 : (orbitOf m A₁).Nonempty := ⟨A₁, mem_orbitOf_self m _⟩
    have hne2 : (orbitOf n A₂).Nonempty := ⟨A₂, mem_orbitOf_self n _⟩
    rw [matProdEquiv_orbit h A, hmeA]
    simp [Set.fst_image_prod _ hne2, Set.snd_image_prod hne1 _]

private lemma sum_div_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, d * s (m * n / d) =
      (∑ d₁ ∈ m.divisors, d₁ * s (m / d₁)) * (∑ d₂ ∈ n.divisors, d₂ * s (n / d₂)) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 * p.2)
    (fun d => (Nat.gcd d m, Nat.gcd d n)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d m, by omega⟩, ⟨Nat.gcd_dvd_right d n, by omega⟩⟩
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    have hc1 : (p.1).Coprime n := h.coprime_dvd_left hp.1.1
    have hc2 : m.Coprime (p.2) := h.coprime_dvd_right hp.2.1
    have hg1 : Nat.gcd (p.1 * p.2) m = p.1 := by
      rw [mul_comm, Nat.gcd_comm, hc2.symm.gcd_mul_left_cancel_right]
      exact Nat.gcd_eq_right hp.1.1
    have hg2 : Nat.gcd (p.1 * p.2) n = p.2 := by
      rw [Nat.gcd_comm, hc1.gcd_mul_left_cancel_right]
      exact Nat.gcd_eq_right hp.2.1
    exact Prod.ext hg1 hg2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hcop : (d.gcd m).Coprime (d.gcd n) :=
      (h.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
    have h1 : d.gcd m * d.gcd n ∣ d :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
    have hdn : d ∣ d.gcd m * n := by
      have h' : d ∣ Nat.gcd (d * n) (m * n) := Nat.dvd_gcd (dvd_mul_right d n) hd.1
      rwa [Nat.gcd_mul_right] at h'
    have h2 : d ∣ d.gcd m * d.gcd n := by
      have h' : d ∣ Nat.gcd (d * d.gcd m) (n * d.gcd m) :=
        Nat.dvd_gcd (dvd_mul_right d _) (by rwa [mul_comm])
      rw [Nat.gcd_mul_right] at h'
      rwa [mul_comm] at h'
    dsimp only
    exact Nat.dvd_antisymm h1 h2
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mul_div_mul_comm hp.1.1 hp.2.1]
    have hc : (m / p.1).Coprime (n / p.2) :=
      (h.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.1)).coprime_dvd_right (Nat.div_dvd_of_dvd hp.2.1)
    rw [s_mul_of_coprime hc]
    ring

private lemma proj_cast_eq_zero_iff {p e k : ℕ} (hp : p.Prime) (hk : k ≤ e) (x : ZMod (p ^ e)) :
    ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) x = 0 ↔ p ^ k ∣ x.val := by
  haveI : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have hx : ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) x = (x.val : ZMod (p ^ k)) := by
    have h1 : (x.val : ZMod (p ^ e)) = x := ZMod.natCast_zmod_val x
    conv_lhs => rw [← h1, map_natCast]
  rw [hx, ZMod.natCast_eq_zero_iff]

private def isScalarMod (p e k : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) : Prop :=
  p ^ k ∣ (A 0 1).val ∧ p ^ k ∣ (A 1 0).val ∧ p ^ k ∣ (A 0 0 - A 1 1).val

private instance (p e k : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) :
    Decidable (isScalarMod p e k A) :=
  inferInstanceAs (Decidable (p ^ k ∣ (A 0 1).val ∧ p ^ k ∣ (A 1 0).val ∧ p ^ k ∣ (A 0 0 - A 1 1).val))

private lemma isScalarMod_zero (p e : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) :
    isScalarMod p e 0 A := by
  simp [isScalarMod]

private lemma isScalarMod_conj {p e k : ℕ} (hp : p.Prime) (hk : k ≤ e)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
    (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
    isScalarMod p e k (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * A *
      (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) ↔ isScalarMod p e k A := by
  let π := ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))
  have hiff (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) :
      isScalarMod p e k M ↔
        M.map π = (π (M 0 0)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
    simp only [isScalarMod, ← proj_cast_eq_zero_iff hp hk, map_sub, sub_eq_zero]
    constructor
    · rintro ⟨h01, h10, h00⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [π, Matrix.smul_apply, Matrix.one_apply, h01, h10, h00]
    · intro hM
      have h01 := congrFun (congrFun hM 0) 1
      have h10 := congrFun (congrFun hM 1) 0
      have h11 := congrFun (congrFun hM 1) 1
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one] at h01 h10 h11
      exact ⟨h01, h10, h11.symm⟩
  have hconj (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
      (Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      isScalarMod p e k M → isScalarMod p e k
        (((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * M *
          (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) := by
    intro hM
    rw [hiff] at hM
    let C := ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * M *
      (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
    have hmap : C.map π =
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π * M.map π *
        (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π := by
      simp only [C, Matrix.map_mul]
    have hinv : ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π *
        (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π = 1 := by
      rw [← Matrix.map_mul]
      have hq : ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
          (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
        norm_cast; simp
      rw [hq, Matrix.map_one π (map_zero π) (map_one π)]
    have hC : C.map π = (π (M 0 0)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
      rw [hmap, hM, Matrix.mul_smul, Matrix.smul_mul, mul_one, hinv]
    have hC00 : π (C 0 0) = π (M 0 0) := by
      have := congrFun (congrFun hC 0) 0
      simpa using this
    rw [hiff, hC00]
    exact hC
  constructor
  · intro hC
    have := hconj _ P⁻¹ hC
    have heq : ((P⁻¹⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
        (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * A *
          (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) *
        (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) = A := by
      norm_cast
      simp [mul_assoc]
    rwa [heq] at this
  · exact hconj A P

private def level (p e : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) : ℕ :=
  (Finset.range (e + 1)).sup (fun k => if isScalarMod p e k A then k else 0)

private lemma level_le (p e : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) :
    level p e A ≤ e := by
  unfold level
  refine Finset.sup_le fun k hk => ?_
  rw [Finset.mem_range] at hk
  split_ifs <;> omega

private lemma le_level_of_isScalarMod {p e k : ℕ} (hk : k ≤ e)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) (h : isScalarMod p e k A) :
    k ≤ level p e A := by
  unfold level
  have hmem : k ∈ Finset.range (e + 1) := Finset.mem_range.2 (by omega)
  have hle := Finset.le_sup (f := fun m => if isScalarMod p e m A then m else 0) hmem
  simpa [h] using hle

private lemma isScalarMod_of_le {p e k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))} (hA : isScalarMod p e k₂ A) :
    isScalarMod p e k₁ A := by
  rcases hA with ⟨h01, h10, h00⟩
  have hdvd : p ^ k₁ ∣ p ^ k₂ := pow_dvd_pow p h
  exact ⟨dvd_trans hdvd h01, dvd_trans hdvd h10, dvd_trans hdvd h00⟩

private lemma isScalarMod_level (p e : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) :
    isScalarMod p e (level p e A) A := by
  by_cases h0 : level p e A = 0
  · rw [h0]
    exact isScalarMod_zero p e A
  · have hex : ∃ k ∈ Finset.range (e + 1),
        level p e A = (if isScalarMod p e k A then k else 0) := by
      have hne : (Finset.range (e + 1)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
      exact Finset.exists_mem_eq_sup (Finset.range (e + 1)) hne
        (fun k => if isScalarMod p e k A then k else 0)
    rcases hex with ⟨k, _, hk⟩
    split_ifs at hk with hs
    · exact hk ▸ hs
    · exact False.elim (h0 hk)

private lemma not_isScalarMod_succ_level {p e : ℕ}
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) (hle : level p e A < e) :
    ¬ isScalarMod p e (level p e A + 1) A := by
  intro h
  have := le_level_of_isScalarMod (by omega) A h
  omega

private lemma level_conj {p e : ℕ} (hp : p.Prime) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
    (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
    level p e (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * A *
      (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) = level p e A := by
  unfold level
  refine Finset.sup_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [isScalarMod_conj hp (Nat.lt_succ_iff.1 hk) A P]

private def lamOf (p e : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) :
    ZMod (p ^ (level p e A)) :=
  ZMod.castHom (pow_dvd_pow p (level_le p e A)) (ZMod (p ^ (level p e A))) (A 0 0)

private lemma lamOf_sq {p e : ℕ} (hp : p.Prime)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) (hA : A.det = 1) :
    (lamOf p e A) ^ 2 = 1 := by
  let j := level p e A
  let π := ZMod.castHom (pow_dvd_pow p (level_le p e A)) (ZMod (p ^ j))
  have hs := isScalarMod_level p e A
  have h01 : π (A 0 1) = 0 := (proj_cast_eq_zero_iff hp (level_le p e A) (A 0 1)).2 hs.1
  have h00 : π (A 0 0) = π (A 1 1) := by
    have h := (proj_cast_eq_zero_iff hp (level_le p e A) (A 0 0 - A 1 1)).2 hs.2.2
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hdet := congrArg π hA
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one, h01, zero_mul, sub_zero, ← h00,
    ← sq] at hdet
  exact hdet

private lemma zmod_castHom_heq {m n₁ n₂ : ℕ} (h : n₁ = n₂) (h1 : n₁ ∣ m) (h2 : n₂ ∣ m)
    (x : ZMod m) :
    HEq (ZMod.castHom h1 (ZMod n₁) x) (ZMod.castHom h2 (ZMod n₂) x) := by
  subst h
  exact HEq.rfl

private lemma lamOf_conj {p e : ℕ} (hp : p.Prime)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
    (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
    HEq (lamOf p e (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * A *
      (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))))) (lamOf p e A) := by
  have hj := level_conj hp A P
  let C := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * A *
    (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
  let j := level p e A
  let π := ZMod.castHom (pow_dvd_pow p (level_le p e A)) (ZMod (p ^ j))
  have hs := isScalarMod_level p e A
  have hAmap : A.map π = (π (A 0 0)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ j))) := by
    have h01 : π (A 0 1) = 0 := (proj_cast_eq_zero_iff hp (level_le p e A) (A 0 1)).2 hs.1
    have h10 : π (A 1 0) = 0 := (proj_cast_eq_zero_iff hp (level_le p e A) (A 1 0)).2 hs.2.1
    have h11 : π (A 1 1) = π (A 0 0) := by
      have h := (proj_cast_eq_zero_iff hp (level_le p e A) (A 0 0 - A 1 1)).2 hs.2.2
      rw [map_sub, sub_eq_zero] at h
      exact h.symm
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.smul_apply, Matrix.one_apply, h01, h10, h11]
  have hinv : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π *
      (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π = 1 := by
    rw [← Matrix.map_mul]
    have hq : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
      norm_cast; simp
    rw [hq, Matrix.map_one π (map_zero π) (map_one π)]
  have hCmap : C.map π = (π (A 0 0)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ j))) := by
    have hm : C.map π = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π * A.map π *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))).map π := by
      simp only [C, Matrix.map_mul]
    rw [hm, hAmap, Matrix.mul_smul, Matrix.smul_mul, mul_one, hinv]
  have hC00 : π (C 0 0) = π (A 0 0) := by
    have := congrFun (congrFun hCmap 0) 0
    simpa using this
  have hC00_heq : HEq (lamOf p e C) (π (C 0 0)) :=
    zmod_castHom_heq (congrArg (p ^ ·) hj) _ _ (C 0 0)
  exact hC00_heq.trans (heq_of_eq hC00)

private lemma unit_of_sq_one {p j e : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (_he : 1 ≤ e)
    (lam : ZMod (p ^ j)) (hlam : lam ^ 2 = 1) :
    IsUnit (lam.val : ZMod (p ^ e)) := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.isUnit_iff_coprime]
  refine (hp.coprime_iff_not_dvd.2 (fun hdiv => ?_)).symm.pow_right e
  have hlam0 : (lam.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff lam.val p).2 hdiv
  let π := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
  have hp1 : π lam = 0 := by
    have hl : (lam.val : ZMod (p ^ j)) = lam := ZMod.natCast_zmod_val lam
    conv_lhs => rw [← hl, map_natCast]
    exact hlam0
  have hp2 := congrArg π hlam
  rw [map_pow, map_one, hp1, zero_pow (by decide)] at hp2
  haveI : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one hp2

private noncomputable def rep (p e : ℕ) (_hp : p.Prime) (_he : 1 ≤ e) (j : Fin (e + 1))
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
  if j.1 = 0 then
    !![0, -1; 1, (b.val : ZMod (p ^ e))]
  else if j.1 = e then
    !![(lam.1.val : ZMod (p ^ e)), 0; 0, (lam.1.val : ZMod (p ^ e))]
  else
    let lamLift : ZMod (p ^ e) := (lam.1.val : ZMod (p ^ e))
    let r : ZMod (p ^ e) := (((lamLift ^ 2 - 1).val / p ^ j.1 : ℕ) : ZMod (p ^ e))
    let bLift : ZMod (p ^ e) := (b.val : ZMod (p ^ e))
    let tLift : ZMod (p ^ e) :=
      -(Ring.inverse lamLift) * (r - (p : ZMod (p ^ e)) ^ j.1 * bLift)
    !![lamLift, (p : ZMod (p ^ e)) ^ j.1 * bLift;
      (p : ZMod (p ^ e)) ^ j.1, lamLift + (p : ZMod (p ^ e)) ^ j.1 * tLift]

private lemma rep_zero {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1)) (hj0 : j.1 = 0)
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    rep p e hp he j lam b = !![0, -1; 1, (b.val : ZMod (p ^ e))] := by
  unfold rep; rw [if_pos hj0]

private lemma rep_eq_e {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1))
    (hj0 : j.1 ≠ 0) (hje : j.1 = e)
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    rep p e hp he j lam b =
      !![(lam.1.val : ZMod (p ^ e)), 0; 0, (lam.1.val : ZMod (p ^ e))] := by
  unfold rep; rw [if_neg hj0, if_pos hje]

private lemma rep_interior {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1))
    (hj0 : j.1 ≠ 0) (hje : j.1 ≠ e)
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    rep p e hp he j lam b =
      let lamLift : ZMod (p ^ e) := (lam.1.val : ZMod (p ^ e))
      let r : ZMod (p ^ e) := (((lamLift ^ 2 - 1).val / p ^ j.1 : ℕ) : ZMod (p ^ e))
      let bLift : ZMod (p ^ e) := (b.val : ZMod (p ^ e))
      let tLift : ZMod (p ^ e) :=
        -(Ring.inverse lamLift) * (r - (p : ZMod (p ^ e)) ^ j.1 * bLift)
      !![lamLift, (p : ZMod (p ^ e)) ^ j.1 * bLift;
        (p : ZMod (p ^ e)) ^ j.1, lamLift + (p : ZMod (p ^ e)) ^ j.1 * tLift] := by
  unfold rep; rw [if_neg hj0, if_neg hje]

private lemma sq_cast_eq_one {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] (x : ZMod a)
    (hx : x ^ 2 = 1) :
    (x.val : ZMod b) ^ 2 = 1 := by
  subst hab
  rw [ZMod.natCast_zmod_val, hx]

private lemma rep_det {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1))
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    (rep p e hp he j lam b).det = 1 := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have : NeZero (p ^ j.1) := ⟨(pow_pos hp.pos j.1).ne'⟩
  by_cases hj0 : j.1 = 0
  · rw [rep_zero hp he j hj0]
    simp [Matrix.det_fin_two]
  · by_cases hje : j.1 = e
    · rw [rep_eq_e hp he j hj0 hje]
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      rw [← sq]
      exact sq_cast_eq_one (congrArg (p ^ ·) hje) lam.1 lam.2
    · rw [rep_interior hp he j hj0 hje]
      have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
      have hje' : j.1 ≤ e := Nat.le_of_lt_succ j.2
      let lamLift : ZMod (p ^ e) := (lam.1.val : ZMod (p ^ e))
      let r : ZMod (p ^ e) := (((lamLift ^ 2 - 1).val / p ^ j.1 : ℕ) : ZMod (p ^ e))
      let bLift : ZMod (p ^ e) := (b.val : ZMod (p ^ e))
      let tLift : ZMod (p ^ e) :=
        -(Ring.inverse lamLift) * (r - (p : ZMod (p ^ e)) ^ j.1 * bLift)
      have hu : IsUnit lamLift := unit_of_sq_one hp hj1 he lam.1 lam.2
      have hmul_inv : lamLift * Ring.inverse lamLift = 1 := Ring.mul_inverse_cancel lamLift hu
      let π := ZMod.castHom (pow_dvd_pow p hje') (ZMod (p ^ j.1))
      have hdvd : p ^ j.1 ∣ (lamLift ^ 2 - 1).val := by
        rw [← proj_cast_eq_zero_iff hp hje', map_sub, map_pow, map_one]
        have hl : π lamLift = lam.1 := by
          change ZMod.castHom (pow_dvd_pow p hje') (ZMod (p ^ j.1)) (lam.1.val : ZMod (p ^ e)) =
            lam.1
          rw [map_natCast, ZMod.natCast_zmod_val]
        rw [hl, lam.2, sub_self]
      have hr : (p : ZMod (p ^ e)) ^ j.1 * r = lamLift ^ 2 - 1 := by
        dsimp [r]
        have hnat : p ^ j.1 * ((lamLift ^ 2 - 1).val / p ^ j.1) = (lamLift ^ 2 - 1).val :=
          Nat.mul_div_cancel' hdvd
        have hcast := congrArg (Nat.cast (R := ZMod (p ^ e))) hnat
        push_cast at hcast
        rwa [ZMod.natCast_zmod_val] at hcast
      simp only [Matrix.det_fin_two]
      calc lamLift * (lamLift + (p : ZMod (p ^ e)) ^ j.1 * tLift) -
            (p : ZMod (p ^ e)) ^ j.1 * bLift * (p : ZMod (p ^ e)) ^ j.1
          = lamLift ^ 2 + (p : ZMod (p ^ e)) ^ j.1 * (lamLift * tLift -
              (p : ZMod (p ^ e)) ^ j.1 * bLift) := by ring
        _ = lamLift ^ 2 - (p : ZMod (p ^ e)) ^ j.1 * r := by
              dsimp [tLift]
              linear_combination (p : ZMod (p ^ e)) ^ j.1 * (r - (p : ZMod (p ^ e)) ^ j.1 * bLift) *
                (-hmul_inv)
        _ = 1 := by rw [hr]; ring

private lemma level_rep {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1))
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    level p e (rep p e hp he j lam b) = j.1 := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have hjle : j.1 ≤ e := Nat.le_of_lt_succ j.2
  haveI : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have hne_div : ∀ k : ℕ, k < e → ¬ p ^ (k + 1) ∣ p ^ k := by
    intro k _ hd
    have hpow : p ^ k * p ∣ p ^ k * 1 := by simpa [pow_succ] using hd
    have hp1 : p ∣ 1 := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).1 hpow
    exact hp.not_dvd_one hp1
  by_cases hj0 : j.1 = 0
  · rw [rep_zero hp he j hj0]
    suffices h0 : level p e !![(0 : ZMod (p ^ e)), -1; 1, (b.val : ZMod (p ^ e))] = 0 from
      h0.trans hj0.symm
    refine le_antisymm ?_ (Nat.zero_le _)
    by_contra hgt
    have h1 : 1 ≤ level p e !![(0 : ZMod (p ^ e)), -1; 1, (b.val : ZMod (p ^ e))] := by omega
    have hs := isScalarMod_of_le h1 (isScalarMod_level p e _)
    have h10 := hs.2.1
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ZMod.val_one] at h10
    exact hp.not_dvd_one (by simpa using h10)
  · by_cases hje : j.1 = e
    · rw [rep_eq_e hp he j hj0 hje]
      suffices heq : level p e
          !![(lam.1.val : ZMod (p ^ e)), 0; 0, (lam.1.val : ZMod (p ^ e))] = e from
        heq.trans hje.symm
      refine le_antisymm (level_le p e _) ?_
      refine le_level_of_isScalarMod le_rfl _ ?_
      simp [isScalarMod]
    · rw [rep_interior hp he j hj0 hje]
      have hjlt : j.1 < e := by omega
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have h1 : j.1 + 1 ≤ level p e _ := Nat.succ_le_of_lt (not_le.1 hgt)
        have hs := isScalarMod_of_le h1 (isScalarMod_level p e _)
        have h10 := hs.2.1
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h10
        have hlt_pe : p ^ j.1 < p ^ e := Nat.pow_lt_pow_right hp.one_lt hjlt
        have hval : ((p : ZMod (p ^ e)) ^ j.1).val = p ^ j.1 := by
          rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pe]
        rw [hval] at h10
        exact hne_div j.1 hjlt h10
      · refine le_level_of_isScalarMod hjle _ ?_
        have hdvd_pow (x : ZMod (p ^ e)) : p ^ j.1 ∣ ((p : ZMod (p ^ e)) ^ j.1 * x).val := by
          rw [← proj_cast_eq_zero_iff hp hjle, map_mul, ← Nat.cast_pow, map_natCast,
            ZMod.natCast_self, zero_mul]
        refine ⟨hdvd_pow _, ?_, ?_⟩
        · simpa using hdvd_pow 1
        · let t : ZMod (p ^ e) := -(Ring.inverse (lam.1.val : ZMod (p ^ e))) *
            (((((lam.1.val : ZMod (p ^ e)) ^ 2 - 1).val / p ^ j.1 : ℕ) : ZMod (p ^ e)) -
              (p : ZMod (p ^ e)) ^ j.1 * (b.val : ZMod (p ^ e)))
          change p ^ j.1 ∣ ((lam.1.val : ZMod (p ^ e)) -
            ((lam.1.val : ZMod (p ^ e)) + (p : ZMod (p ^ e)) ^ j.1 * t)).val
          have hsub : (lam.1.val : ZMod (p ^ e)) -
              ((lam.1.val : ZMod (p ^ e)) + (p : ZMod (p ^ e)) ^ j.1 * t) =
              -((p : ZMod (p ^ e)) ^ j.1 * t) := by ring
          rw [hsub, ← proj_cast_eq_zero_iff hp hjle, map_neg, neg_eq_zero,
            proj_cast_eq_zero_iff hp hjle]
          exact hdvd_pow t

private lemma lamOf_rep {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1))
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b : ZMod (p ^ (e - j.1))) :
    HEq (lamOf p e (rep p e hp he j lam b)) lam.1 := by
  have : NeZero (p ^ j.1) := ⟨(pow_pos hp.pos j.1).ne'⟩
  have hj := level_rep hp he j lam b
  have h1 : HEq (lamOf p e (rep p e hp he j lam b))
      (ZMod.castHom (pow_dvd_pow p (Nat.le_of_lt_succ j.2)) (ZMod (p ^ j.1))
        (rep p e hp he j lam b 0 0)) :=
    zmod_castHom_heq (congrArg (p ^ ·) hj) _ _ (rep p e hp he j lam b 0 0)
  refine h1.trans ?_
  by_cases hj0 : j.1 = 0
  · have : Subsingleton (ZMod (p ^ j.1)) := by
      rw [hj0, pow_zero]; infer_instance
    exact heq_of_eq (Subsingleton.elim _ _)
  · by_cases hje : j.1 = e
    · rw [rep_eq_e hp he j hj0 hje]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, map_natCast, ZMod.natCast_zmod_val]
      exact HEq.rfl
    · rw [rep_interior hp he j hj0 hje]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, map_natCast, ZMod.natCast_zmod_val]
      exact HEq.rfl

private lemma rep_inj_b {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (j : Fin (e + 1))
    (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1}) (b₁ b₂ : ZMod (p ^ (e - j.1)))
    (hconj : orbitOf (p ^ e) (rep p e hp he j lam b₁) =
      orbitOf (p ^ e) (rep p e hp he j lam b₂)) :
    b₁ = b₂ := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have : NeZero (p ^ (e - j.1)) := ⟨(pow_pos hp.pos (e - j.1)).ne'⟩
  rw [orbitOf_eq_iff] at hconj
  rcases hconj with ⟨P, hP⟩
  by_cases hj0 : j.1 = 0
  · have htr := congrArg Matrix.trace hP
    have htr_conj : ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * rep p e hp he j lam b₁ *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))).trace) =
        (rep p e hp he j lam b₁).trace := by
      rw [Matrix.trace_mul_cycle]
      have hinv : (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
        norm_cast; simp
      rw [hinv, one_mul]
    rw [htr_conj, rep_zero hp he j hj0, rep_zero hp he j hj0] at htr
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add] at htr
    have hcast : b₁.val = b₂.val := by
      have he0 : e - j.1 = e := by omega
      have hpeq : p ^ (e - j.1) = p ^ e := congrArg (p ^ ·) he0
      have hmod1 : b₁.val < p ^ e := hpeq ▸ ZMod.val_lt b₁
      have hmod2 : b₂.val < p ^ e := hpeq ▸ ZMod.val_lt b₂
      have htrv := congrArg ZMod.val htr
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmod1,
        Nat.mod_eq_of_lt hmod2] at htrv
      exact htrv.symm
    exact ZMod.val_injective (p ^ (e - j.1)) hcast
  by_cases hje : j.1 = e
  · have : Subsingleton (ZMod (p ^ (e - j.1))) := by
      rw [show e - j.1 = 0 by omega, pow_zero]; infer_instance
    exact Subsingleton.elim b₁ b₂
  have hjlt : j.1 < e := by omega
  let lamLift : ZMod (p ^ e) := (lam.1.val : ZMod (p ^ e))
  let R1 := rep p e hp he j lam b₁
  let R2 := rep p e hp he j lam b₂
  have hsub : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * (R1 - lamLift • (1 : Matrix (Fin 2) (Fin 2) _)) *
      (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) =
      R2 - lamLift • (1 : Matrix (Fin 2) (Fin 2) _) := by
    have hinv : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
      norm_cast; simp
    calc ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * (R1 - lamLift • 1) *
          (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
        = (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * R1 *
          (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) -
          lamLift • (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * 1 *
          (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = R2 - lamLift • 1 := by rw [← hP, mul_one, hinv]
  let B1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
    !![0, (b₁.val : ZMod (p ^ e)); 1,
      -(Ring.inverse lamLift) * ((((lamLift ^ 2 - 1).val / p ^ j.1 : ℕ) : ZMod (p ^ e)) -
        (p : ZMod (p ^ e)) ^ j.1 * (b₁.val : ZMod (p ^ e)))]
  let B2 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
    !![0, (b₂.val : ZMod (p ^ e)); 1,
      -(Ring.inverse lamLift) * ((((lamLift ^ 2 - 1).val / p ^ j.1 : ℕ) : ZMod (p ^ e)) -
        (p : ZMod (p ^ e)) ^ j.1 * (b₂.val : ZMod (p ^ e)))]
  have hR1 : R1 - lamLift • (1 : Matrix (Fin 2) (Fin 2) _) = (p : ZMod (p ^ e)) ^ j.1 • B1 := by
    dsimp [R1]
    rw [rep_interior hp he j hj0 hje]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [B1, lamLift] <;> ring
  have hR2 : R2 - lamLift • (1 : Matrix (Fin 2) (Fin 2) _) = (p : ZMod (p ^ e)) ^ j.1 • B2 := by
    dsimp [R2]
    rw [rep_interior hp he j hj0 hje]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [B2, lamLift] <;> ring
  rw [hR1, hR2, Matrix.mul_smul, Matrix.smul_mul] at hsub
  have hdvd_ej : p ^ (e - j.1) ∣ p ^ e := pow_dvd_pow p (Nat.sub_le e j.1)
  let π := ZMod.castHom hdvd_ej (ZMod (p ^ (e - j.1)))
  have hmod_zero : ∀ x : ZMod (p ^ e), (p : ZMod (p ^ e)) ^ j.1 * x = 0 → π x = 0 := by
    intro x hx
    have hdvd_pe : p ^ e ∣ p ^ j.1 * x.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rwa [ZMod.natCast_zmod_val]
    have he_eq : p ^ e = p ^ j.1 * p ^ (e - j.1) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hjlt)]
    have hdvd_pe' : p ^ j.1 * p ^ (e - j.1) ∣ p ^ j.1 * x.val :=
      dvd_trans (dvd_of_eq he_eq.symm) hdvd_pe
    have hdvd_rem : p ^ (e - j.1) ∣ x.val :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j.1)).1 hdvd_pe'
    have hx_cast : (x.val : ZMod (p ^ e)) = x := ZMod.natCast_zmod_val x
    conv_lhs => rw [← hx_cast, map_natCast]
    exact (ZMod.natCast_eq_zero_iff x.val (p ^ (e - j.1))).2 hdvd_rem
  have hconj_π :
      π.mapMatrix ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * π.mapMatrix B1 *
      π.mapMatrix (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = π.mapMatrix B2 := by
    ext r s
    have hdiff := congrFun (congrFun hsub r) s
    rw [← sub_eq_zero] at hdiff
    have hsm : (p : ZMod (p ^ e)) ^ j.1 *
        ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * B1 *
          (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))) r s - B2 r s) = 0 := by
      simpa [Matrix.smul_apply, smul_eq_mul, mul_sub] using hdiff
    have hz := hmod_zero _ hsm
    rw [map_sub, sub_eq_zero] at hz
    change (π.mapMatrix (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * B1 *
      (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))))) r s = (π.mapMatrix B2) r s at hz
    rwa [map_mul, map_mul] at hz
  have hdet_eq := congrArg Matrix.det hconj_π
  have hinv_π : π.mapMatrix ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
      π.mapMatrix (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
    rw [← map_mul]
    have hq : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
        (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
      norm_cast; simp
    rw [hq, map_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hinv_π, Matrix.det_one,
    one_mul] at hdet_eq
  have hb1 : (π.mapMatrix B1).det = -b₁ := by
    simp [B1, Matrix.det_fin_two]
  have hb2 : (π.mapMatrix B2).det = -b₂ := by
    simp [B2, Matrix.det_fin_two]
  rw [hb1, hb2] at hdet_eq
  exact neg_inj.1 hdet_eq

private lemma nonscalar_witness {p : ℕ}
    (B : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hns : ¬ (B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 0 0 = B 1 1)) :
    ∃ v : Fin 2 → ZMod p,
      (Matrix.of (fun r c : Fin 2 => if c = 0 then v r else (B *ᵥ v) r)).det ≠ 0 := by
  by_cases h10 : B 1 0 ≠ 0
  · refine ⟨![1, 0], ?_⟩
    simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, h10]
  · by_cases h01 : B 0 1 ≠ 0
    · refine ⟨![0, 1], ?_⟩
      simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, h01]
    · push_neg at h10 h01
      have h00 : B 0 0 ≠ B 1 1 := fun h => hns ⟨h01, h10, h⟩
      refine ⟨![1, 1], ?_⟩
      simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10]
      exact sub_ne_zero.2 h00.symm

private lemma exists_rep_of_det_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) (hA : A.det = 1) :
    ∃ (j : Fin (e + 1)) (lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1})
      (b : ZMod (p ^ (e - j.1))),
      orbitOf (p ^ e) A = orbitOf (p ^ e) (rep p e hp he j lam b) := by
  haveI : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let j_val := level p e A
  have hjle : j_val ≤ e := level_le p e A
  haveI : NeZero (p ^ j_val) := ⟨(pow_pos hp.pos j_val).ne'⟩
  let j : Fin (e + 1) := ⟨j_val, Nat.lt_succ_of_le hjle⟩
  haveI : NeZero (p ^ (e - j.1)) := ⟨(pow_pos hp.pos (e - j.1)).ne'⟩
  let lam : {x : ZMod (p ^ j.1) // x ^ 2 = 1} := ⟨lamOf p e A, lamOf_sq hp A hA⟩
  by_cases hje : j.1 = e
  · have hs := isScalarMod_level p e A
    have hpeq : p ^ level p e A = p ^ e := congrArg (p ^ ·) hje
    have h01 : A 0 1 = 0 := by
      have hd : p ^ e ∣ (A 0 1).val := dvd_trans (dvd_of_eq hpeq.symm) hs.1
      exact (ZMod.val_eq_zero (A 0 1)).1 (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt (A 0 1)))
    have h10 : A 1 0 = 0 := by
      have hd : p ^ e ∣ (A 1 0).val := dvd_trans (dvd_of_eq hpeq.symm) hs.2.1
      exact (ZMod.val_eq_zero (A 1 0)).1 (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt (A 1 0)))
    have h11 : A 1 1 = A 0 0 := by
      have hd : p ^ e ∣ (A 0 0 - A 1 1).val := dvd_trans (dvd_of_eq hpeq.symm) hs.2.2
      have hz := (ZMod.val_eq_zero (A 0 0 - A 1 1)).1
        (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt (A 0 0 - A 1 1)))
      exact (sub_eq_zero.1 hz).symm
    have hlam_eq : (lam.1.val : ZMod (p ^ e)) = A 0 0 := by
      have hcast : (ZMod.castHom (pow_dvd_pow p hjle) (ZMod (p ^ j_val)) (A 0 0)).val =
          (A 0 0).val := by
        have h1 : ZMod.castHom (pow_dvd_pow p hjle) (ZMod (p ^ j_val)) (A 0 0) =
            ((A 0 0).val : ZMod (p ^ j_val)) := by
          have ha : ((A 0 0).val : ZMod (p ^ e)) = A 0 0 := ZMod.natCast_zmod_val (A 0 0)
          conv_lhs => rw [← ha, map_natCast]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (hpeq.symm ▸ ZMod.val_lt (A 0 0))]
      change ((ZMod.castHom (pow_dvd_pow p hjle) (ZMod (p ^ j_val)) (A 0 0)).val : ZMod (p ^ e)) =
        A 0 0
      rw [hcast, ZMod.natCast_zmod_val]
    refine ⟨j, lam, 0, ?_⟩
    have hA_eq : A = rep p e hp he j lam 0 := by
      rw [rep_eq_e hp he j (by omega) hje]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [h01, h10, h11, hlam_eq]
    rw [hA_eq]
  have hjlt : j.1 < e := by omega
  let lamLift : ZMod (p ^ e) := if j.1 = 0 then 0 else (lam.1.val : ZMod (p ^ e))
  have hsA := isScalarMod_level p e A
  have hdvd_entry (r s : Fin 2) :
      p ^ j.1 ∣ (A r s - (if r = s then lamLift else 0)).val := by
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · have h00_eq : p ^ j.1 ∣ (A 0 0 - lamLift).val := by
        rw [← proj_cast_eq_zero_iff hp hjle, map_sub]
        have hlam_lift : lamLift = (lam.1.val : ZMod (p ^ e)) := if_neg hj0
        rw [hlam_lift, map_natCast, ZMod.natCast_zmod_val]
        exact sub_self _
      fin_cases r <;> fin_cases s
      · simpa using h00_eq
      · simpa using hsA.1
      · simpa using hsA.2.1
      · simp only [↓reduceIte]
        change p ^ j.1 ∣ (A 1 1 - lamLift).val
        have hsub : A 1 1 - lamLift = (A 0 0 - lamLift) - (A 0 0 - A 1 1) := by ring
        rw [hsub, ← proj_cast_eq_zero_iff hp hjle, map_sub]
        have h1 := (proj_cast_eq_zero_iff hp hjle _).2 h00_eq
        have h2 := (proj_cast_eq_zero_iff hp hjle _).2 hsA.2.2
        rw [h1, h2, sub_self]
  let B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := Matrix.of fun r s =>
    (((A r s - (if r = s then lamLift else 0)).val / p ^ j.1 : ℕ) : ZMod (p ^ e))
  have hB_eq : A - lamLift • (1 : Matrix (Fin 2) (Fin 2) _) = (p : ZMod (p ^ e)) ^ j.1 • B := by
    ext r s
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, B,
      Matrix.of_apply]
    have hnat := Nat.mul_div_cancel' (hdvd_entry r s)
    have hcast := congrArg (Nat.cast (R := ZMod (p ^ e))) hnat
    push_cast at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    by_cases hrs : r = s
    · subst hrs
      simpa using hcast.symm
    · simpa [hrs] using hcast.symm
  let πp := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  have hB_ns : ¬ ((B.map πp) 0 1 = 0 ∧ (B.map πp) 1 0 = 0 ∧ (B.map πp) 0 0 = (B.map πp) 1 1) := by
    rintro ⟨h01, h10, h00⟩
    apply not_isScalarMod_succ_level A hjlt
    have hdiv_p (r s : Fin 2) (hzero : (B.map πp) r s = 0) :
        p ^ (j.1 + 1) ∣ (A r s - (if r = s then lamLift else 0)).val := by
      have hp_dvd_B : p ∣ (B r s).val := by
        have h1 : ((B r s).val : ZMod p) = 0 := by
          have := hzero
          simp only [Matrix.map_apply, B, Matrix.of_apply, map_natCast] at this
          have hx : ((A r s - (if r = s then lamLift else 0)).val / p ^ j.1) < p ^ (e - j.1) :=
            Nat.div_lt_of_lt_mul (by
              rw [← pow_add, Nat.add_sub_cancel' hjle]
              exact ZMod.val_lt _)
          have hlt_pe : ((A r s - (if r = s then lamLift else 0)).val / p ^ j.1) < p ^ e :=
            lt_of_lt_of_le hx (Nat.pow_le_pow_right hp.pos (Nat.sub_le e j.1))
          dsimp [B]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pe]
          exact this
        exact (ZMod.natCast_eq_zero_iff _ p).1 h1
      have hdiv1 : p ^ (j.1 + 1) ∣ p ^ j.1 * (B r s).val := by
        rw [pow_succ]
        exact mul_dvd_mul_left (p ^ j.1) hp_dvd_B
      have hBval : (B r s).val = (A r s - (if r = s then lamLift else 0)).val / p ^ j.1 := by
        dsimp [B]
        have hx : ((A r s - (if r = s then lamLift else 0)).val / p ^ j.1) < p ^ e :=
          lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by
            rw [← pow_add, Nat.add_sub_cancel' hjle]
            exact ZMod.val_lt _)) (Nat.pow_le_pow_right hp.pos (Nat.sub_le e j.1))
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
      rw [hBval, Nat.mul_div_cancel' (hdvd_entry r s)] at hdiv1
      exact hdiv1
    have hA01 := hdiv_p 0 1 h01
    have hA10 := hdiv_p 1 0 h10
    have hA00_diff : p ^ (j.1 + 1) ∣ (A 0 0 - A 1 1).val := by
      have hd_B : p ∣ (B 0 0 - B 1 1).val := by
        have h1 : πp (B 0 0 - B 1 1) = 0 := by
          simpa [Matrix.map_apply, map_sub, sub_eq_zero] using h00
        have hcast : ((B 0 0 - B 1 1).val : ZMod (p ^ e)) = B 0 0 - B 1 1 :=
          ZMod.natCast_zmod_val _
        have h2 : (((B 0 0 - B 1 1).val : ℕ) : ZMod p) = 0 := by
          conv_lhs => rw [← map_natCast πp, hcast]
          exact h1
        exact (ZMod.natCast_eq_zero_iff _ p).1 h2
      have hpow : (p : ZMod (p ^ e)) ^ j.1 * (B 0 0 - B 1 1) = A 0 0 - A 1 1 := by
        have h0 := congrFun (congrFun hB_eq 0) 0
        have h1 := congrFun (congrFun hB_eq 1) 1
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
          mul_one] at h0 h1
        linear_combination -h0 + h1
      have hd1 : p ^ (j.1 + 1) ∣ p ^ j.1 * (B 0 0 - B 1 1).val := by
        rw [pow_succ]
        exact mul_dvd_mul_left _ hd_B
      have heq : (p : ZMod (p ^ e)) ^ j.1 * (B 0 0 - B 1 1) =
          ((p ^ j.1 * (B 0 0 - B 1 1).val : ℕ) : ZMod (p ^ e)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [← proj_cast_eq_zero_iff hp (by omega : j.1 + 1 ≤ e), ← hpow, heq, map_natCast,
        ZMod.natCast_eq_zero_iff]
      exact hd1
    exact ⟨by simpa using hA01, by simpa using hA10, hA00_diff⟩
  obtain ⟨v0, hv0⟩ := nonscalar_witness (B.map πp) hB_ns
  let v : Fin 2 → ZMod (p ^ e) := fun r => ((v0 r).val : ZMod (p ^ e))
  let Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
    Matrix.of fun r c => if c = 0 then v r else (B *ᵥ v) r
  have hQ_det_unit : IsUnit Q.det := by
    have hπQ : Q.map πp =
        Matrix.of (fun r c : Fin 2 => if c = 0 then v0 r else ((B.map πp) *ᵥ v0) r) := by
      ext r c
      by_cases hc : c = 0
      · subst hc
        simp [Q, v, πp]
      · simp only [Matrix.map_apply, Q, Matrix.of_apply, hc, ↓reduceIte, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, map_add, map_mul, v, πp, map_natCast, ZMod.natCast_zmod_val]
    have hdet_ne : πp Q.det ≠ 0 := by
      have := (πp.map_det Q).symm
      rw [show πp.mapMatrix Q = Q.map πp from rfl, hπQ] at this
      rwa [this] at hv0
    have hnot_dvd : ¬ p ∣ Q.det.val := by
      intro hd
      apply hdet_ne
      have hx : (Q.det.val : ZMod (p ^ e)) = Q.det := ZMod.natCast_zmod_val Q.det
      conv_lhs => rw [← hx, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ p).2 hd
    have hcop : Q.det.val.Coprime (p ^ e) := (hp.coprime_iff_not_dvd.2 hnot_dvd).symm.pow_right e
    have hunit := (ZMod.isUnit_iff_coprime Q.det.val (p ^ e)).2 hcop
    rwa [ZMod.natCast_zmod_val] at hunit
  let QU : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e)) := Matrix.nonsingInvUnit Q hQ_det_unit
  let C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
    ((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * A *
    (QU : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
  have hQU_eq : (QU : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = Q := rfl
  have hQ_col0 : Q *ᵥ ![1, 0] = v := by
    ext r
    simp [Q, Matrix.mulVec, dotProduct]
  have hQ_col1 : Q *ᵥ ![0, 1] = B *ᵥ v := by
    ext r
    simp [Q, Matrix.mulVec, dotProduct]
  have hC_col0 : C *ᵥ ![1, 0] = ![lamLift, (p : ZMod (p ^ e)) ^ j.1] := by
    have hA_v : A *ᵥ v = lamLift • v + (p : ZMod (p ^ e)) ^ j.1 • (B *ᵥ v) := by
      have := congrArg (· *ᵥ v) hB_eq
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
      linear_combination this
    have hinvQ : ((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * Q = 1 := by
      have : ((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *
          (QU : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) = 1 := by
        norm_cast; simp
      rwa [hQU_eq] at this
    have hmul_v (u : Fin 2 → ZMod (p ^ e)) :
        ((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *ᵥ (Q *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hinvQ, Matrix.one_mulVec]
    calc C *ᵥ ![1, 0]
        = ((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *ᵥ (A *ᵥ (Q *ᵥ ![1, 0])) := by
          dsimp [C]
          rw [hQU_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = ((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *ᵥ
            (lamLift • v + (p : ZMod (p ^ e)) ^ j.1 • (B *ᵥ v)) := by
          rw [hQ_col0, hA_v]
      _ = lamLift • (((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *ᵥ (Q *ᵥ ![1, 0])) +
          (p : ZMod (p ^ e)) ^ j.1 • (((QU⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ e))) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) *ᵥ (Q *ᵥ ![0, 1])) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hQ_col0, hQ_col1]
      _ = lamLift • ![1, 0] + (p : ZMod (p ^ e)) ^ j.1 • ![0, 1] := by
          rw [hmul_v, hmul_v]
      _ = ![lamLift, (p : ZMod (p ^ e)) ^ j.1] := by
          ext r
          fin_cases r <;> simp
  have hC00 : C 0 0 = lamLift := by
    have := congrFun hC_col0 0
    simpa [Matrix.mulVec, dotProduct] using this
  have hC10 : C 1 0 = (p : ZMod (p ^ e)) ^ j.1 := by
    have := congrFun hC_col0 1
    simpa [Matrix.mulVec, dotProduct] using this
  have hCdet : C.det = 1 := by
    rw [← hA]
    exact orbitOf_det (p ^ e) ⟨QU, rfl⟩
  by_cases hj0 : j.1 = 0
  · let b : ZMod (p ^ (e - j.1)) := ((C 1 1).val : ZMod (p ^ (e - j.1)))
    have hlam0 : lamLift = 0 := by simp [lamLift, hj0]
    have hC01 : C 0 1 = -1 := by
      have hd := hCdet
      rw [Matrix.det_fin_two, hC00, hC10, hlam0, hj0, pow_zero, zero_mul, zero_sub, mul_one] at hd
      exact neg_eq_iff_eq_neg.1 hd
    have hC11 : (b.val : ZMod (p ^ e)) = C 1 1 := by
      dsimp [b]
      have he0 : e - j.1 = e := by omega
      have hmod : (C 1 1).val < p ^ (e - j.1) := by rw [he0]; exact ZMod.val_lt _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod, ZMod.natCast_zmod_val]
    refine ⟨j, lam, b, ?_⟩
    rw [(orbitOf_eq_iff (p ^ e) _ _).2 ⟨QU, rfl⟩]
    have hC_eq : C = rep p e hp he j lam b := by
      rw [rep_zero hp he j hj0]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [hC00, hC01, hC10, hC11, hlam0, hj0]
    exact congrArg (orbitOf (p ^ e)) hC_eq
  · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
    have hsC : isScalarMod p e j.1 C := (isScalarMod_conj hp hjle A QU).2 hsA
    let b : ZMod (p ^ (e - j.1)) := (((C 0 1).val / p ^ j.1 : ℕ) : ZMod (p ^ (e - j.1)))
    have hb_eq : (p : ZMod (p ^ e)) ^ j.1 * (b.val : ZMod (p ^ e)) = C 0 1 := by
      dsimp [b]
      have hlt_b : (C 0 1).val / p ^ j.1 < p ^ (e - j.1) :=
        Nat.div_lt_of_lt_mul (by
          rw [← pow_add, Nat.add_sub_cancel' hjle]
          exact ZMod.val_lt _)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_b]
      have hnat := Nat.mul_div_cancel' hsC.1
      have hcast := congrArg (Nat.cast (R := ZMod (p ^ e))) hnat
      push_cast at hcast
      rwa [ZMod.natCast_zmod_val] at hcast
    have hlam_eq : lamLift = (lam.1.val : ZMod (p ^ e)) := if_neg hj0
    have hR_det := rep_det hp he j lam b
    let R := rep p e hp he j lam b
    have hR_00 : R 0 0 = lamLift := by
      dsimp [R]
      rw [rep_interior hp he j hj0 hje]
      simp [hlam_eq]
    have hR_01 : R 0 1 = C 0 1 := by
      dsimp [R]
      rw [rep_interior hp he j hj0 hje]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hb_eq
    have hR_10 : R 1 0 = C 1 0 := by
      dsimp [R]
      rw [rep_interior hp he j hj0 hje]
      simp [hC10]
    have hdet_diff : R.det - C.det = 0 := by rw [hR_det, hCdet, sub_self]
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hR_00, hR_01, hR_10, hC00, hC10] at hdet_diff
    have hlam_diff : lamLift * (R 1 1 - C 1 1) = 0 := by linear_combination hdet_diff
    have hu : IsUnit lamLift := by
      rw [hlam_eq]
      exact unit_of_sq_one hp hj1 he lam.1 lam.2
    have h11_eq : R 1 1 = C 1 1 :=
      sub_eq_zero.1 ((IsUnit.mul_right_eq_zero hu).1 hlam_diff)
    refine ⟨j, lam, b, ?_⟩
    rw [(orbitOf_eq_iff (p ^ e) _ _).2 ⟨QU, rfl⟩]
    have hC_eq : C = R := by
      ext r s
      fin_cases r <;> fin_cases s <;> simp [hC00, hR_00, hR_01, hR_10, h11_eq]
    exact congrArg (orbitOf (p ^ e)) hC_eq

private lemma a_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    a (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ (e - j) * s (p ^ j) := by
  letI (k : ℕ) : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  unfold a
  have hcard_T : Fintype.card
      (Σ j : Fin (e + 1), {x : ZMod (p ^ j.1) // x ^ 2 = 1} × ZMod (p ^ (e - j.1))) =
      ∑ j ∈ Finset.range (e + 1), p ^ (e - j) * s (p ^ j) := by
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun j =>
      Fintype.card ({x : ZMod (p ^ j) // x ^ 2 = 1} × ZMod (p ^ (e - j)))) (e + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Fintype.card_prod, ZMod.card]
    have hsj : Fintype.card {x : ZMod (p ^ j) // x ^ 2 = 1} = s (p ^ j) := by
      unfold s
      have hset : ({x : ZMod (p ^ j) | x ^ 2 = 1} : Set (ZMod (p ^ j))) =
          ((Finset.univ.filter (fun x : ZMod (p ^ j) => x ^ 2 = 1) : Finset (ZMod (p ^ j))) :
            Set (ZMod (p ^ j))) := by
        ext x
        simp
      rw [hset, Set.ncard_coe_finset, Fintype.card_subtype]
    rw [hsj, mul_comm]
  rw [← hcard_T, ← Nat.card_eq_fintype_card, ← Set.ncard_univ
    (Σ j : Fin (e + 1), {x : ZMod (p ^ j.1) // x ^ 2 = 1} × ZMod (p ^ (e - j.1)))]
  symm
  refine Set.ncard_congr
    (fun (t : Σ j : Fin (e + 1), {x : ZMod (p ^ j.1) // x ^ 2 = 1} × ZMod (p ^ (e - j.1))) _ =>
      orbitOf (p ^ e) (rep p e hp he t.1 t.2.1 t.2.2)) ?_ ?_ ?_
  · rintro ⟨j, lam, b⟩ _
    exact ⟨rep p e hp he j lam b, rep_det hp he j lam b, rfl⟩
  · rintro ⟨j₁, lam₁, b₁⟩ ⟨j₂, lam₂, b₂⟩ _ _ heq
    rw [orbitOf_eq_iff] at heq
    rcases heq with ⟨P, hP⟩
    have hj_eq : j₁.1 = j₂.1 := by
      have h1 := level_rep hp he j₁ lam₁ b₁
      have h2 := level_rep hp he j₂ lam₂ b₂
      rw [← h1, ← h2, hP, level_conj hp]
    have hj_fin : j₁ = j₂ := Fin.ext hj_eq
    subst hj_fin
    have hlam_eq : lam₁ = lam₂ := by
      apply Subtype.ext
      have h1 := lamOf_rep hp he j₁ lam₁ b₁
      have h2 := lamOf_rep hp he j₁ lam₂ b₂
      have hc := lamOf_conj hp (rep p e hp he j₁ lam₁ b₁) P
      rw [← hP] at hc
      exact eq_of_heq (h1.symm.trans (hc.symm.trans h2))
    subst hlam_eq
    have hb_eq : b₁ = b₂ := rep_inj_b hp he j₁ lam₁ b₁ b₂ (by rw [orbitOf_eq_iff]; exact ⟨P, hP⟩)
    subst hb_eq
    rfl
  · rintro S ⟨A, hA, rfl⟩
    obtain ⟨j, lam, b, hS⟩ := exists_rep_of_det_one hp he A hA
    exact ⟨⟨j, lam, b⟩, Set.mem_univ _, hS.symm⟩

private lemma main_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    a (p ^ e) = ∑ d ∈ (p ^ e).divisors, d * s (p ^ e / d) := by
  rw [a_prime_pow hp he, Nat.sum_divisors_prime_pow hp]
  conv_rhs => rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjle : j ≤ e := by omega
  have hdiv : p ^ e / p ^ (e - j) = p ^ j := by
    rw [Nat.pow_div (Nat.sub_le e j) hp.pos, Nat.sub_sub_self hjle]
  rw [hdiv]

end OMA.A364847Proof

open OMA.A364847Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a364847.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [a_one, Nat.divisors_one, Finset.sum_singleton, one_mul, Nat.div_self zero_lt_one, s_one]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let e := n.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
      let m := n / p ^ e
      have hm_mul : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hm_mul
        omega
      have hcop : (p ^ e).Coprime m := by
        refine (hp.coprime_iff_not_dvd.2 ?_).pow_left e
        exact Nat.not_dvd_ordCompl hp (by omega)
      rw [← hm_mul, a_mul_of_coprime hcop, sum_div_mul_of_coprime (pow_pos hp.pos e) hm1 hcop,
        main_prime_pow hp he]
      congr 1
      by_cases hm_eq : m = 1
      · rw [hm_eq, a_one, Nat.divisors_one, Finset.sum_singleton, one_mul,
          Nat.div_self zero_lt_one, s_one]
      · have hmlt : m < n := by
          have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe hm1
            _ = n := hm_mul
        exact ih m hmlt hm1
