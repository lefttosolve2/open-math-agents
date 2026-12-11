import OMAStatements.S_mo_316103

namespace OMA.S_mo_316103

private def intervalEquiv (X : ℕ) : Interval X ≃ Fin (2 * X - 1) where
  toFun z := ⟨(z.val + (X : ℤ) - 1).toNat, by
    have h := abs_lt.mp z.property
    omega⟩
  invFun i := ⟨(i.val : ℤ) + 1 - X, by
    have h := i.isLt
    apply abs_lt.mpr
    omega⟩
  left_inv z := by
    apply Subtype.ext
    have h := abs_lt.mp z.property
    change (((z.val + (X : ℤ) - 1).toNat : ℕ) : ℤ) + 1 - X = z.val
    omega
  right_inv i := by
    apply Fin.ext
    change ((i.val : ℤ) + 1 - X + X - 1).toNat = i.val
    omega

private theorem boxCard (X Y : ℕ) :
    Nat.card (Box X Y) = (2 * X - 1) * (2 * Y - 1) := by
  simp [Box, Nat.card_prod, Nat.card_congr (intervalEquiv X), Nat.card_congr (intervalEquiv Y)]

private theorem rootCount (a b : Block) (X Y U V : ℕ) (h : TwoWay a b X Y U V) :
    Nat.card (Roots a b X Y U V) = (2 * X - 1) * (2 * Y - 1) ∧
    Nat.card (Roots a b X Y U V) = (2 * U - 1) * (2 * V - 1) ∧
    Nat.card (Box X Y × Box U V) = Nat.card (Roots a b X Y U V) ^ 2 := by
  classical
  have hl : Function.Bijective (fun r : Roots a b X Y U V => r.val.1) := by
    constructor
    · rintro ⟨⟨p,q⟩,hp⟩ ⟨⟨p',q'⟩,hp'⟩ (rfl : p = p')
      obtain ⟨w, _, hw⟩ := h.1 p
      exact Subtype.ext (Prod.ext rfl ((hw q hp).trans (hw q' hp').symm))
    · intro p
      obtain ⟨q, hq, _⟩ := h.1 p
      exact ⟨⟨(p,q), hq⟩, rfl⟩
  have hr : Function.Bijective (fun r : Roots a b X Y U V => r.val.2) := by
    constructor
    · rintro ⟨⟨p,q⟩,hq⟩ ⟨⟨p',q'⟩,hq'⟩ (rfl : q = q')
      obtain ⟨w, _, hw⟩ := h.2 q
      exact Subtype.ext (Prod.ext ((hw p hq).trans (hw p' hq').symm) rfl)
    · intro q
      obtain ⟨p, hp, _⟩ := h.2 q
      exact ⟨⟨(p,q), hp⟩, rfl⟩
  have cl := Nat.card_congr (Equiv.ofBijective _ hl)
  have cr := Nat.card_congr (Equiv.ofBijective _ hr)
  exact ⟨cl.trans (boxCard X Y), cr.trans (boxCard U V), by
    rw [Nat.card_prod, ← cl, ← cr, pow_two]⟩

private theorem eliminantOfSurjective {X : ℕ} {R : Type}
    {coordinate : R → Interval X} (hs : Function.Surjective coordinate) :
    EliminantBound coordinate := by
  intro P hP hroot
  let e := intervalEquiv X
  let f : Fin (2 * X - 1) ↪ ℚ :=
    ⟨fun i => (e.symm i).val, by
      intro i j hij
      apply e.symm.injective
      apply Subtype.ext
      change ((e.symm i).val : ℚ) = ((e.symm j).val : ℚ) at hij
      exact_mod_cast hij⟩
  let Z := Finset.univ.map f
  have hz : Z.val ⊆ P.roots := by
    intro x hx
    change x ∈ Z at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨r, hr⟩ := hs (e.symm i)
    apply (Polynomial.mem_roots hP).mpr
    change P.eval ((e.symm i).val : ℚ) = 0
    rw [← hr]
    exact hroot r
  simpa [Z] using Polynomial.card_le_degree_of_subset_roots hz

private theorem allEliminants (a b : Block) (X Y U V : ℕ)
    (hx : 0 < X) (hy : 0 < Y) (hu : 0 < U) (hv : 0 < V)
    (h : TwoWay a b X Y U V) :
    EliminantBound (fun r : Roots a b X Y U V => r.val.1.1) ∧
    EliminantBound (fun r : Roots a b X Y U V => r.val.1.2) ∧
    EliminantBound (fun r : Roots a b X Y U V => r.val.2.1) ∧
    EliminantBound (fun r : Roots a b X Y U V => r.val.2.2) := by
  have left (p : Box X Y) : ∃ r : Roots a b X Y U V, r.val.1 = p := by
    obtain ⟨q, hq, _⟩ := h.1 p
    exact ⟨⟨(p, q), hq⟩, rfl⟩
  have right (q : Box U V) : ∃ r : Roots a b X Y U V, r.val.2 = q := by
    obtain ⟨p, hp, _⟩ := h.2 q
    exact ⟨⟨(p, q), hp⟩, rfl⟩
  let origin {D : ℕ} (hD : 0 < D) : Interval D := ⟨0, by exact_mod_cast hD⟩
  refine ⟨eliminantOfSurjective ?_, eliminantOfSurjective ?_,
    eliminantOfSurjective ?_, eliminantOfSurjective ?_⟩
  · intro z
    obtain ⟨r, hr⟩ := left (z, origin hy)
    exact ⟨r, congrArg Prod.fst hr⟩
  · intro z
    obtain ⟨r, hr⟩ := left (origin hx, z)
    exact ⟨r, congrArg Prod.snd hr⟩
  · intro z
    obtain ⟨r, hr⟩ := right (z, origin hv)
    exact ⟨r, congrArg Prod.fst hr⟩
  · intro z
    obtain ⟨r, hr⟩ := right (origin hu, z)
    exact ⟨r, congrArg Prod.snd hr⟩

/-- The lower-place term has absolute value at most three times the square
of the box radius. -/
private theorem lowTermBound {X : ℕ} (x y : Interval X) :
    |(1 + 2 * y.val) * x.val| ≤ 3 * (X : ℤ) ^ 2 := by
  have hx := x.property
  have hy := y.property
  have h : |1 + 2 * y.val| ≤ 1 + 2 * |y.val| := by
    calc
      _ ≤ |(1 : ℤ)| + |2 * y.val| := abs_add_le _ _
      _ = _ := by rw [abs_mul]; norm_num
  have hh : |1 + 2 * y.val| ≤ 3 * (X : ℤ) := by
    have := abs_nonneg y.val
    omega
  rw [abs_mul]
  calc
    _ ≤ (3 * (X : ℤ)) * X := mul_le_mul hh hx.le (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem blockInjective {X : ℕ} {B : ℤ} (hB : 6 * (X : ℤ) ^ 2 < B) :
    Function.Injective (fun p : Box X X => (Block.mk 1 2 B).eval p.1.val p.2.val) := by
  intro p q h
  have hdiff : B * (p.2.val - q.2.val) =
      (1 + 2 * q.2.val) * q.1.val - (1 + 2 * p.2.val) * p.1.val := by
    unfold Block.eval at h
    linarith only [h]
  have hp := lowTermBound p.1 p.2
  have hq := lowTermBound q.1 q.2
  have hB0 : 0 < B := lt_of_le_of_lt (by positivity) hB
  have hy : p.2.val = q.2.val := by
    by_contra ne
    have hy1 : (1 : ℤ) ≤ |p.2.val - q.2.val| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr ne)
      omega
    have : B ≤ |B * (p.2.val - q.2.val)| := by
      rw [abs_mul, abs_of_pos hB0]
      simpa using mul_le_mul_of_nonneg_left hy1 hB0.le
    have hs : |(1 + 2 * q.2.val) * q.1.val - (1 + 2 * p.2.val) * p.1.val| ≤
        |(1 + 2 * q.2.val) * q.1.val| + |(1 + 2 * p.2.val) * p.1.val| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    rw [hdiff] at this
    omega
  have hz : (1 + 2 * q.2.val) * (q.1.val - p.1.val) = 0 := by
    rw [hy, sub_self, mul_zero] at hdiff
    linarith only [hdiff]
  have hcoef : 1 + 2 * q.2.val ≠ 0 := by omega
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hcoef)
  exact Prod.ext (Subtype.ext hx.symm) (Subtype.ext hy)

private theorem symmetricTwoWay {X : ℕ} {B : ℤ} (hB : 6 * (X : ℤ) ^ 2 < B) :
    TwoWay ⟨1,2,B⟩ ⟨-1,-2,-B⟩ X X X X := by
  have hh (p q : Box X X) :
      IsRoot ⟨1,2,B⟩ ⟨-1,-2,-B⟩ p q ↔
        (Block.mk 1 2 B).eval p.1.val p.2.val = (Block.mk 1 2 B).eval q.1.val q.2.val := by
    unfold IsRoot Block.eval
    constructor <;> intro h <;> linarith only [h]
  exact ⟨fun p => ⟨p, (hh p p).mpr rfl, fun q h => (blockInjective hB ((hh p q).mp h)).symm⟩,
    fun q => ⟨q, (hh q q).mpr rfl, fun p h => blockInjective hB ((hh p q).mp h)⟩⟩

private theorem squareLePower (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

private theorem beyondPolynomial (C d : ℕ) : ∃ m : ℕ, 0 < m ∧ C * (m + 1) ^ d < 2 ^ m := by
  let t := C + 2 * d + 5
  let m := 2 ^ t
  have hm : 0 < m := by positivity
  have htd : d + 2 ≤ t := by omega
  have htm : t ^ 2 ≤ m := squareLePower t (by omega)
  have hC : C < m := by
    have hCt : C < t := by dsimp [t]; omega
    have htpos : 0 < t := by omega
    exact hCt.trans_le ((by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right t htpos : t ≤ t ^ 2).trans htm)
  have hExp : t + (t + 1) * d ≤ m := by
    nlinarith [Nat.mul_le_mul_left (t + 1) htd]
  have hBase : m + 1 ≤ 2 ^ (t + 1) := by
    rw [pow_succ]
    change m + 1 ≤ m * 2
    omega
  refine ⟨m, hm, ?_⟩
  calc
    _ < m * (m + 1) ^ d := Nat.mul_lt_mul_of_pos_right hC (by positivity)
    _ ≤ m * (2 ^ (t + 1)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBase d)
    _ = 2 ^ (t + (t + 1) * d) := by
      change 2 ^ t * (2 ^ (t + 1)) ^ d = _
      rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hExp

private theorem quadraticDoesNotSplit (B : ℤ) :
    NoQuadraticSplit ⟨1,2,B⟩ ⟨-1,-2,-B⟩ := by
  rintro ⟨u, v, h⟩
  have h0 := h ![1,0,0,0]
  have h1 := h ![0,1,0,0]
  have h2 := h ![0,0,1,0]
  have h3 := h ![0,0,0,1]
  have h01 := h ![1,1,0,0]
  have h23 := h ![0,0,1,1]
  have h02 := h ![1,0,1,0]
  have h03 := h ![1,0,0,1]
  simp [Fin.sum_univ_four] at h0 h1 h2 h3 h01 h23 h02 h03
  have h1' := mul_eq_zero.mpr h1
  have h2' := mul_eq_zero.mpr h2
  have h3' := mul_eq_zero.mpr h3
  have h02' := mul_eq_zero.mpr h02
  have h03' := mul_eq_zero.mpr h03
  rcases h0 with hz | hz
  · have hv : v 0 ≠ 0 := by
      intro hz'
      rw [hz, hz', zero_add, zero_add, h1'] at h01
      norm_num at h01
    have hz2 : u 2 = 0 := by
      rw [hz, zero_add, mul_add, h2', add_zero] at h02'
      exact (mul_eq_zero.mp h02').resolve_right hv
    have hz3 : u 3 = 0 := by
      rw [hz, zero_add, mul_add, h3', add_zero] at h03'
      exact (mul_eq_zero.mp h03').resolve_right hv
    norm_num [hz2, hz3] at h23
  · have hu : u 0 ≠ 0 := by
      intro hz'
      rw [hz, hz', zero_add, zero_add, h1'] at h01
      norm_num at h01
    have hz2 : v 2 = 0 := by
      rw [hz, zero_add, add_mul, h2', add_zero] at h02'
      exact (mul_eq_zero.mp h02').resolve_left hu
    have hz3 : v 3 = 0 := by
      rw [hz, zero_add, add_mul, h3', add_zero] at h03'
      exact (mul_eq_zero.mp h03').resolve_left hu
    norm_num [hz2, hz3] at h23

private theorem family (k C d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a b : Block,
      let X : ℕ := 2 ^ m
      let W := Height a b X X X X
      FullSupport a ∧ FullSupport b ∧ a.linearX = 1 ∧ NoQuadraticSplit a b ∧
      TwoWay a b X X X X ∧
      W = 2 ^ (3 + m * (k + 9)) ∧ X ^ k < W ∧ X ^ 8 < W ∧
      max (X ^ 4) (X ^ 4) < W ∧ max (X ^ 4) (X ^ 2) ^ 3 < W ^ 2 ∧
      C * (m + 1) ^ d < Nat.card (Roots a b X X X X) := by
  obtain ⟨m, hm, hpoly⟩ := beyondPolynomial C d
  let X : ℕ := 2 ^ m
  have hX : 0 < X := by positivity
  have hX1 : 1 ≤ X := hX
  let B : ℕ := 8 * X ^ (k + 8)
  have hx2 : X ^ 2 ≤ X ^ (k + 8) := Nat.pow_le_pow_right hX (by omega)
  have hBn : 6 * X ^ 2 < B := by
    dsimp [B]
    nlinarith [show 0 < X ^ 2 by positivity]
  have hB : 6 * (X : ℤ) ^ 2 < (B : ℤ) := by exact_mod_cast hBn
  let a : Block := ⟨1,2,B⟩
  let b : Block := ⟨-1,-2,-(B : ℤ)⟩
  have htw : TwoWay a b X X X X := symmetricTwoWay hB
  have hXleB : 2 * X ≤ B := by
    nlinarith [Nat.le_mul_of_pos_right X hX, hBn]
  have hW : Height a b X X X X = B * X := by
    have hb1 : X ≤ B * X := by nlinarith [Nat.mul_le_mul_right X hXleB]
    have hb2 : 2 * X * X ≤ B * X := Nat.mul_le_mul_right X hXleB
    simp [Height, Block.height, a, b, hb1, hb2]
  have hW' : Height a b X X X X = 8 * X ^ (k + 9) := by
    rw [hW]
    change 8 * X ^ (k + 8) * X = _
    rw [Nat.mul_assoc, ← pow_succ]
  have hlt {j : ℕ} (hj : j ≤ k + 9) : X ^ j < Height a b X X X X := by
    have hle := Nat.pow_le_pow_right hX hj
    rw [hW']
    nlinarith [show 0 < X ^ (k + 9) by positivity]
  have hBs : B ≠ 0 := by omega
  have hsize : X ≤ Nat.card (Roots a b X X X X) := by
    rw [(rootCount a b X X X X htw).1]
    have hle : X ≤ 2 * X - 1 := by omega
    exact hle.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨m, hm, a, b, ?_, ?_, rfl, quadraticDoesNotSplit B, htw, ?_,
    hlt (by omega), hlt (by omega), ?_, ?_, hpoly.trans_le hsize⟩
  · simp [FullSupport, a, hBs]
  · simp [FullSupport, b, hBs]
  · rw [hW']
    change 2 ^ 3 * (2 ^ m) ^ (k + 9) = _
    rw [← pow_mul, ← pow_add]
  · simpa using hlt (j := 4) (by omega)
  · have hle : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by decide)
    rw [max_eq_left hle, ← pow_mul]
    change X ^ 12 < Height a b X X X X ^ 2
    have h8 := hlt (j := 8) (by omega)
    have hp := Nat.pow_lt_pow_left h8 (by decide : 2 ≠ 0)
    exact (Nat.pow_le_pow_right hX (by decide : 12 ≤ 8 * 2)).trans_lt (by simpa only [pow_mul] using hp)

end OMA.S_mo_316103

theorem OMA.solution : type_of% @OMA.S_mo_316103.main :=
  ⟨OMA.S_mo_316103.rootCount, OMA.S_mo_316103.allEliminants, OMA.S_mo_316103.family⟩
