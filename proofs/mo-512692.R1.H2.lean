import OMAReductions.R_mo_512692_R1

open OMA.S_mo_512692

namespace OMA.Mo512692PointCount

private def hForm {K : Type*} : Model K → BinaryForm K 3 := fun ⟨h, _⟩ => h
private def fForm {K : Type*} : Model K → BinaryForm K 6 := fun ⟨_, f⟩ => f

private theorem eval_scale {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    {d : ℕ} (f : BinaryForm K d) (s x z : L) :
    evalForm ι f (s * x) (s * z) = s ^ d * evalForm ι f x z := by
  rw [evalForm, evalForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : j.val + (d - j.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  simp only [mul_pow]
  have hp : s ^ d = s ^ j.val * s ^ (d - j.val) := by
    calc
      s ^ d = s ^ (j.val + (d - j.val)) := congrArg (fun n : ℕ => s ^ n) he.symm
      _ = _ := pow_add ..
  rw [hp]
  ring

private theorem eqn_scale {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (M : Model K) (s x z y : L) :
    equation ι M (s * x) (s * z) (s ^ 3 * y) = s ^ 6 * equation ι M x z y := by
  simp only [equation, eval_scale]
  ring

private def Raw {K L : Type*} [Field K] [Field L] (ι : K →+* L) (M : Model K) :=
  {p : L × L × L // (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ equation ι M p.1 p.2.1 p.2.2 = 0}

private abbrev Chart {K L : Type*} [Field K] [Field L] (ι : K →+* L) (M : Model K) :=
  (Σ x : L, {y : L // equation ι M x 1 y = 0}) ⊕ {y : L // equation ι M 1 0 y = 0}

private abbrev Scale (L : Type*) [Field L] := {s : L // s ≠ 0}

private theorem unscale {K L : Type*} [Field K] [Field L] (ι : K →+* L) (M : Model K)
    {s : L} (x z y : L) (h : equation ι M x z y = 0) :
    equation ι M (x / s) (z / s) (y / s ^ 3) = 0 := by
  simpa only [div_eq_mul_inv, mul_comm, inv_pow] using
    ((eqn_scale ι M s⁻¹ x z y).trans (by rw [h, mul_zero]))

private noncomputable def chartEquiv {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (M : Model K) : (Scale L × Chart ι M) ≃ Raw ι M := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨s, hs⟩, ⟨x, y⟩ | y⟩
    · exact ⟨(s * x, s, s ^ 3 * y), Or.inr hs, by
        change equation ι M (s * x) s (s ^ 3 * y) = 0
        simpa using (eqn_scale ι M s x 1 y).trans (by rw [y.property, mul_zero])⟩
    · exact ⟨(s, 0, s ^ 3 * y), Or.inl hs, by
        change equation ι M s 0 (s ^ 3 * y) = 0
        simpa using (eqn_scale ι M s 1 0 y).trans (by rw [y.property, mul_zero])⟩
  · rintro ⟨⟨x, z, y⟩, hn, he⟩
    change equation ι M x z y = 0 at he
    by_cases hz : z = 0
    · have hx : x ≠ 0 := hn.resolve_right (fun h => h hz)
      exact ⟨⟨x, hx⟩, Sum.inr ⟨y / x ^ 3, by simpa [hz, hx] using unscale ι M (s := x) x z y he⟩⟩
    · exact ⟨⟨z, hz⟩, Sum.inl ⟨x / z, y / z ^ 3, by simpa [hz] using unscale ι M (s := z) x z y he⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨x, ⟨y, he⟩⟩ | ⟨y, he⟩⟩ <;>
      simp [hs, pow_ne_zero 3 hs, mul_div_cancel_left₀]
    refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro v
      simp [hs, mul_div_cancel_left₀]
    · rfl
  · rintro ⟨⟨x, z, y⟩, hn, he⟩
    by_cases hz : z = 0
    · subst z
      have hx : x ≠ 0 := hn.resolve_right (by simp)
      apply Subtype.ext
      simp [pow_ne_zero 3 hx, mul_div_cancel₀]
    · apply Subtype.ext
      simp [hz, pow_ne_zero 3 hz, mul_div_cancel₀]

private theorem card_raw {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (M : Model K) : Nat.card (Raw ι M) = Nat.card (Scale L) * pointCount ι M := by
  classical
  rw [← Nat.card_congr (chartEquiv ι M), Nat.card_prod, Nat.card_sum, Nat.card_sigma]
  rfl

private theorem iso_identities {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) {M N : Model K} {a b c d u : K} {r : BinaryForm K 3}
    (h : ∀ x z : AlgebraicClosure K,
      let j := algebraMap K (AlgebraicClosure K)
      let X := j a * x + j b * z
      let Z := j c * x + j d * z
      let S := evalForm j r x z
      evalForm j (hForm N) X Z = j u * evalForm j (hForm M) x z - 2 * S ∧
      evalForm j (fForm N) X Z = (j u) ^ 2 * evalForm j (fForm M) x z + S ^ 2 + evalForm j (hForm N) X Z * S)
    (x z : L) :
    let X := ι a * x + ι b * z
    let Z := ι c * x + ι d * z
    let S := evalForm ι r x z
    evalForm ι (hForm N) X Z = ι u * evalForm ι (hForm M) x z - 2 * S ∧
    evalForm ι (fForm N) X Z = (ι u) ^ 2 * evalForm ι (fForm M) x z + S ^ 2 + evalForm ι (hForm N) X Z * S := by
  let : Algebra K L := ι.toAlgebra
  let e : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have hι (v : K) : e (ι v) = algebraMap K (AlgebraicClosure K) v := e.commutes v
  have hev {k : ℕ} (f : BinaryForm K k) (s t : L) : e (evalForm ι f s t) =
      evalForm (algebraMap K (AlgebraicClosure K)) f (e s) (e t) := by
    simp [evalForm, hι]
  dsimp only
  constructor <;> apply e.injective <;> change e _ = e _
  · simpa only [map_sub, map_mul, map_ofNat, hι, hev, map_add] using (h (e x) (e z)).1
  · simpa only [map_add, map_mul, map_pow, hι, hev] using (h (e x) (e z)).2

private theorem point_count_eq {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (M N : Model K) (h : Isomorphic M N) : pointCount ι M = pointCount ι N := by
  classical
  obtain ⟨a, b, c, d, u, hd, hu, r, h⟩ := h
  let X (x z : L) := ι a * x + ι b * z
  let Z (x z : L) := ι c * x + ι d * z
  let S (x z : L) := evalForm ι r x z
  let Y (x z y : L) := ι u * y + S x z
  let D := ι a * ι d - ι b * ι c
  have hD : D ≠ 0 := by
    simpa only [D, map_sub, map_mul] using ((map_ne_zero ι).2 hd)
  have hu' : ι u ≠ 0 := (map_ne_zero ι).2 hu
  let I (x z : L) := (ι d * x - ι b * z) / D
  let J (x z : L) := (ι a * z - ι c * x) / D
  have hI (x z : L) : I (X x z) (Z x z) = x := by
    dsimp [I, X, Z]
    apply (div_eq_iff hD).2
    dsimp [D]
    ring
  have hJ (x z : L) : J (X x z) (Z x z) = z := by
    dsimp [J, X, Z]
    apply (div_eq_iff hD).2
    dsimp [D]
    ring
  have hX (x z : L) : X (I x z) (J x z) = x := by
    dsimp [X, I, J]
    field_simp
    dsimp [D]
    ring
  have hZ (x z : L) : Z (I x z) (J x z) = z := by
    dsimp [Z, I, J]
    field_simp
    dsimp [D]
    ring
  have map_eq (x z y : L) :
      equation ι N (X x z) (Z x z) (Y x z y) = (ι u) ^ 2 * equation ι M x z y := by
    obtain ⟨hh, hf⟩ := iso_identities ι (M := M) (N := N) h x z
    change evalForm ι (hForm N) (X x z) (Z x z) = ι u * evalForm ι (hForm M) x z - 2 * S x z at hh
    change evalForm ι (fForm N) (X x z) (Z x z) =
      (ι u) ^ 2 * evalForm ι (fForm M) x z + (S x z) ^ 2 + evalForm ι (hForm N) (X x z) (Z x z) * S x z at hf
    change Y x z y ^ 2 + evalForm ι (hForm N) (X x z) (Z x z) * Y x z y -
      evalForm ι (fForm N) (X x z) (Z x z) = _
    rw [hf, hh]
    change (ι u * y + S x z) ^ 2 + (ι u * evalForm ι (hForm M) x z - 2 * S x z) *
      (ι u * y + S x z) - ((ι u) ^ 2 * evalForm ι (fForm M) x z + (S x z) ^ 2 +
      (ι u * evalForm ι (hForm M) x z - 2 * S x z) * S x z) =
      (ι u) ^ 2 * (y ^ 2 + evalForm ι (hForm M) x z * y - evalForm ι (fForm M) x z)
    ring
  let f (p : Raw ι M) : Raw ι N := by
    rcases p with ⟨⟨x, z, y⟩, hn, he⟩
    refine ⟨(X x z, Z x z, Y x z y), ?_, ?_⟩
    · change X x z ≠ 0 ∨ Z x z ≠ 0
      by_contra! hz
      have hx' : x = 0 := by rw [← hI x z, hz.1, hz.2]; simp [I]
      have hz' : z = 0 := by rw [← hJ x z, hz.1, hz.2]; simp [J]
      exact hn.elim (fun h => h hx') (fun h => h hz')
    · change equation ι N (X x z) (Z x z) (Y x z y) = 0
      exact (map_eq x z y).trans (by rw [show equation ι M x z y = 0 from he, mul_zero])
  have finj : Function.Injective f := by
    rintro ⟨⟨x, z, y⟩, hn, he⟩ ⟨⟨x', z', y'⟩, hn', he'⟩ hh
    have hx : X x z = X x' z' := congrArg (fun p : Raw ι N => p.val.1) hh
    have hz : Z x z = Z x' z' := congrArg (fun p : Raw ι N => p.val.2.1) hh
    have hy : Y x z y = Y x' z' y' := congrArg (fun p : Raw ι N => p.val.2.2) hh
    have hx' : x = x' := by rw [← hI x z, hx, hz, hI]
    have hz' : z = z' := by rw [← hJ x z, hx, hz, hJ]
    subst x'
    subst z'
    have hy' : y = y' := mul_left_cancel₀ hu' (add_right_cancel hy)
    subst y'
    rfl
  have fsurj : Function.Surjective f := by
    rintro ⟨⟨x, z, y⟩, hn, he⟩
    let x₀ := I x z
    let z₀ := J x z
    let y₀ := (y - S x₀ z₀) / ι u
    have hXX : X x₀ z₀ = x := hX x z
    have hZZ : Z x₀ z₀ = z := hZ x z
    have hYY : Y x₀ z₀ y₀ = y := by
      dsimp [Y, y₀]
      rw [mul_div_cancel₀ _ hu', sub_add_cancel]
    have hn₀ : x₀ ≠ 0 ∨ z₀ ≠ 0 := by
      by_contra! hzero
      have hx : x = 0 := by rw [← hXX, hzero.1, hzero.2]; simp [X]
      have hz : z = 0 := by rw [← hZZ, hzero.1, hzero.2]; simp [Z]
      exact hn.elim (fun h => h hx) (fun h => h hz)
    have he₀ : equation ι M x₀ z₀ y₀ = 0 := by
      have hh := map_eq x₀ z₀ y₀
      rw [hXX, hZZ, hYY, show equation ι N x z y = 0 from he] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hu')
    refine ⟨⟨(x₀, z₀, y₀), hn₀, he₀⟩, Subtype.ext ?_⟩
    change (X x₀ z₀, Z x₀ z₀, Y x₀ z₀ y₀) = (x, z, y)
    rw [hXX, hZZ, hYY]
  have forms := Nat.card_congr (Equiv.ofBijective f ⟨finj, fsurj⟩)
  rw [card_raw, card_raw] at forms
  let : Nonempty (Scale L) := ⟨⟨1, one_ne_zero⟩⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos forms

end OMA.Mo512692PointCount

open OMA.Mo512692PointCount

theorem OMA.solution : OMA.R_mo_512692_R1.H2 := by
  intro p hp L hL hfin ι M N H
  exact ⟨point_count_eq (RingHom.id _) M N H, point_count_eq ι M N H⟩
