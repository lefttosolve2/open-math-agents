import OMAStatements.S_mo_277383
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_277383

/-- Lexicographically consecutive blocks of positions in a path. -/
private def blockPosition {L k : ℕ} (h : 4 * k ≤ L + 1)
    (j : Fin 4) (i : Fin k) : Fin (L + 1) :=
  ⟨j.val * k + i.val, by
    have hj := Nat.mul_le_mul_right k (show j.val + 1 ≤ 4 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hj
    have hi := i.isLt
    omega⟩

private theorem blockPosition_lt {L k : ℕ} (h : 4 * k ≤ L + 1)
    {j j' : Fin 4} (hj : j < j') (i i' : Fin k) :
    blockPosition h j i < blockPosition h j' i' := by
  have hm := Nat.mul_le_mul_right k (show j.val + 1 ≤ j'.val from hj)
  rw [Nat.add_mul, Nat.one_mul] at hm
  change j.val * k + i.val < j'.val * k + i'.val
  have hi := i.isLt
  omega

private theorem upperEstimate (n L : ℕ) (hn : 0 < n)
    (hs : SquareFreePathSystem n L) : L ^ 4 ≤ 12288 * n ^ 3 := by
  classical
  obtain ⟨paths, _, hsimple, hfree⟩ := hs
  let k := (L + 1) / 4
  have hk : 4 * k ≤ L + 1 := by dsimp [k]; omega
  let pick : Fin n × (Fin 4 → Fin k) → (Fin 4 → Fin n) :=
    fun t j => paths t.1 (blockPosition hk j (t.2 j))
  have hfiber (v : Fin 4 → Fin n) :
      ((Finset.univ : Finset (Fin n × (Fin 4 → Fin k))).filter
        (fun t => pick t = v)).card ≤ 3 := by
    let fiber := (Finset.univ : Finset (Fin n × (Fin 4 → Fin k))).filter
      (fun t => pick t = v)
    change fiber.card ≤ 3
    by_contra! h
    have hcard : 4 ≤ Fintype.card fiber := by
      rw [Fintype.card_coe]
      omega
    let e : Fin 4 ↪ fiber :=
      (Fin.castLEEmb hcard).trans (Fintype.equivFin fiber).symm.toEmbedding
    let t : Fin 4 → Fin n × (Fin 4 → Fin k) := fun j => (e j).val
    have ht (j : Fin 4) : pick (t j) = v :=
      (Finset.mem_filter.mp (e j).property).2
    have hp : Function.Injective (fun j => (t j).1) := by
      intro i j hij
      change (t i).1 = (t j).1 at hij
      apply e.injective
      apply Subtype.ext
      apply Prod.ext hij
      funext a
      have he := congrFun ((ht i).trans (ht j).symm) a
      change paths (t i).1 (blockPosition hk a ((t i).2 a)) =
        paths (t j).1 (blockPosition hk a ((t j).2 a)) at he
      rw [← hij] at he
      have hv := congrArg Fin.val (hsimple (t i).1 he)
      change a.val * k + ((t i).2 a).val = a.val * k + ((t j).2 a).val at hv
      exact Fin.ext (Nat.add_left_cancel hv)
    have hvlt (i a b : Fin 4) (hab : a < b) : v a ≠ v b := by
      intro he
      have hpa := congrFun (ht i) a
      have hpb := congrFun (ht i) b
      have he' := hsimple (t i).1 (hpa.trans (he.trans hpb.symm))
      exact (ne_of_lt (blockPosition_lt hk hab ((t i).2 a) ((t i).2 b))) he'
    have hv : Function.Injective v := by
      intro a b hab
      rcases lt_trichotomy a b with h | h | h
      · exact (hvlt 0 a b h hab).elim
      · exact h
      · exact (hvlt 0 b a h hab.symm).elim
    have hbefore (i a b : Fin 4) (hab : a < b) :
        Before (paths (t i).1) (v a) (v b) :=
      ⟨blockPosition hk a ((t i).2 a), blockPosition hk b ((t i).2 b),
        blockPosition_lt hk hab _ _, congrFun (ht i) a, congrFun (ht i) b⟩
    have h01 : (0 : Fin 4) < 1 := by decide
    have h12 : (1 : Fin 4) < 2 := by decide
    have h23 : (2 : Fin 4) < 3 := by decide
    have h03 : (0 : Fin 4) < 3 := by decide
    exact hfree ⟨v, fun j => (t j).1, hv, hp,
      hbefore 0 0 1 h01, hbefore 1 1 2 h12, hbefore 2 2 3 h23, hbefore 3 0 3 h03⟩
  have htotal := Finset.card_le_mul_card_image_of_maps_to
    (f := pick) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) 3 (fun v _ => hfiber v)
  have hcnt : n * k ^ 4 ≤ 3 * n ^ 4 := by simpa using htotal
  have hbound : k ^ 4 ≤ 3 * n ^ 3 := by
    apply le_of_mul_le_mul_left _ hn
    calc
      n * k ^ 4 ≤ 3 * n ^ 4 := hcnt
      _ = n * (3 * n ^ 3) := by ring
  by_cases hsmall : k = 0
  · have hL : L ≤ 3 := by change (L + 1) / 4 = 0 at hsmall; omega
    calc
      L ^ 4 ≤ 3 ^ 4 := Nat.pow_le_pow_left hL _
      _ ≤ 12288 * n ^ 3 := by
        have := Nat.pow_le_pow_left (show 1 ≤ n from hn) 3
        omega
  · have hL : L ≤ 8 * k := by dsimp [k] at hsmall ⊢; omega
    calc
      L ^ 4 ≤ (8 * k) ^ 4 := Nat.pow_le_pow_left hL _
      _ = 4096 * k ^ 4 := by ring
      _ ≤ 4096 * (3 * n ^ 3) := Nat.mul_le_mul_left _ hbound
      _ = 12288 * n ^ 3 := by ring

/-- The point with coordinate x on a path with one slope and three offsets. -/
private def pathPoint {K : Type*} [Field K] (p : K × K × K × K) (x : K) :
    K × K × K × K :=
  (x, p.2.1 + p.1 * x, p.2.2.1 + p.1 * x ^ 2, p.2.2.2 + p.1 * x ^ 3)

private theorem parameter_eq {K : Type*} [Field K] {p q : K × K × K × K}
    {x : K} (h : pathPoint p x = pathPoint q x) (hs : p.1 = q.1) : p = q := by
  apply Prod.ext hs
  have h' := congrArg Prod.snd h
  have hcoordinates : p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2 := by
    simpa only [pathPoint, Prod.snd, hs, Prod.mk.injEq, add_left_inj] using h'
  obtain ⟨h1, h2, h3⟩ := hcoordinates
  exact Prod.ext h1 (Prod.ext h2 h3)

private theorem parameter_eq_of_two_points {K : Type*} [Field K] {p q : K × K × K × K}
    {x y : K} (hxy : x ≠ y) (hx : pathPoint p x = pathPoint q x)
    (hy : pathPoint p y = pathPoint q y) : p = q := by
  apply parameter_eq hx
  have hx' := congrArg (fun z : K × K × K × K => z.2.1) hx
  have hy' := congrArg (fun z : K × K × K × K => z.2.1) hy
  change p.2.1 + p.1 * x = q.2.1 + q.1 * x at hx'
  change p.2.1 + p.1 * y = q.2.1 + q.1 * y at hy'
  have hprod : (p.1 - q.1) * (x - y) = 0 := by linear_combination hx' - hy'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxy))

/-- A cubic vanishing at the last three coordinates isolates the first slope difference. -/
private theorem parameter_eq_of_square {K : Type*} [Field K]
    {p q r s : K × K × K × K} {a b c d : K}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (ha : pathPoint p a = pathPoint s a) (hb : pathPoint q b = pathPoint p b)
    (hc : pathPoint r c = pathPoint q c) (hd : pathPoint s d = pathPoint r d) : p = s := by
  let u := p.1 - s.1
  let v := q.1 - p.1
  let w := r.1 - q.1
  let z := s.1 - r.1
  have h0 : u + v + w + z = 0 := by dsimp [u, v, w, z]; ring
  have h1 : u * a + v * b + w * c + z * d = 0 := by
    dsimp [u, v, w, z]
    linear_combination (norm := (simp only [pathPoint]; ring))
      congrArg (fun x => x.2.1) ha + congrArg (fun x => x.2.1) hb +
      congrArg (fun x => x.2.1) hc + congrArg (fun x => x.2.1) hd
  have h2 : u * a ^ 2 + v * b ^ 2 + w * c ^ 2 + z * d ^ 2 = 0 := by
    dsimp [u, v, w, z]
    linear_combination (norm := (simp only [pathPoint]; ring))
      congrArg (fun x => x.2.2.1) ha + congrArg (fun x => x.2.2.1) hb +
      congrArg (fun x => x.2.2.1) hc + congrArg (fun x => x.2.2.1) hd
  have h3 : u * a ^ 3 + v * b ^ 3 + w * c ^ 3 + z * d ^ 3 = 0 := by
    dsimp [u, v, w, z]
    linear_combination (norm := (simp only [pathPoint]; ring))
      congrArg (fun x => x.2.2.2) ha + congrArg (fun x => x.2.2.2) hb +
      congrArg (fun x => x.2.2.2) hc + congrArg (fun x => x.2.2.2) hd
  have hprod : u * (a - b) * (a - c) * (a - d) = 0 := by
    linear_combination h3 - (b + c + d) * h2 + (b*c + b*d + c*d) * h1 - b*c*d * h0
  apply parameter_eq ha
  apply sub_eq_zero.mp
  have hne := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
    (sub_ne_zero.mpr had)
  have hprod' : u * ((a - b) * (a - c) * (a - d)) = 0 := by
    simpa only [mul_assoc] using hprod
  exact (mul_eq_zero.mp hprod').resolve_right hne

private noncomputable def embedOfCardLe {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : α ↪ β :=
  (Fintype.equivFin α).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin β).symm.toEmbedding)

private theorem fieldConstruction {K : Type*} [Field K] [Fintype K] {n L : ℕ}
    (hL : 1 ≤ L) (hrows : L + 1 ≤ Fintype.card K)
    (hpoints : (L + 1) * Fintype.card K ^ 3 ≤ n) (hpaths : n ≤ Fintype.card K ^ 4) :
    SquareFreePathSystem n L := by
  let coord : Fin (L + 1) ↪ K := embedOfCardLe (by simpa using hrows)
  let vertex : (Fin (L + 1) × K × K × K) ↪ Fin n :=
    embedOfCardLe (by simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hpoints)
  let param : Fin n ↪ K × K × K × K :=
    embedOfCardLe (by simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hpaths)
  let paths : Fin n → Fin (L + 1) → Fin n :=
    fun i t => vertex (t, (pathPoint (param i) (coord t)).2)
  have meet {p q : Fin n} {i j : Fin (L + 1)} (h : paths p i = paths q j) :
      i = j ∧ pathPoint (param p) (coord i) = pathPoint (param q) (coord j) := by
    have he := vertex.injective h
    have hij : i = j := congrArg Prod.fst he
    have htail : (pathPoint (param p) (coord i)).2 = (pathPoint (param q) (coord j)).2 :=
      congrArg (fun z : Fin (L + 1) × K × K × K => z.2) he
    exact ⟨hij, Prod.ext (congrArg coord hij) htail⟩
  refine ⟨paths, ?_, fun p i j h => (meet (p := p) (q := p) h).1, ?_⟩
  · intro p q hpq
    let i : Fin (L + 1) := ⟨0, by omega⟩
    let j : Fin (L + 1) := ⟨1, by omega⟩
    have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i, j] at this
    apply param.injective
    exact parameter_eq_of_two_points (coord.injective.ne hij)
      (meet (congrFun hpq i)).2 (meet (congrFun hpq j)).2
  · rintro ⟨v, p, _, hp, hab, hbc, hcd, had⟩
    obtain ⟨a, b, hab, hp0a, hp0b⟩ := hab
    obtain ⟨b', c, hbc, hp1b, hp1c⟩ := hbc
    obtain ⟨c', d, hcd, hp2c, hp2d⟩ := hcd
    obtain ⟨a', d', _, hp3a, hp3d⟩ := had
    obtain ⟨rfl, hb⟩ := meet (hp1b.trans hp0b.symm)
    obtain ⟨rfl, hc⟩ := meet (hp2c.trans hp1c.symm)
    obtain ⟨rfl, ha⟩ := meet (hp0a.trans hp3a.symm)
    obtain ⟨rfl, hd⟩ := meet (hp3d.trans hp2d.symm)
    have he := parameter_eq_of_square (coord.injective.ne (ne_of_lt hab))
      (coord.injective.ne (ne_of_lt (hab.trans hbc)))
      (coord.injective.ne (ne_of_lt (hab.trans (hbc.trans hcd)))) ha hb hc hd
    exact (by decide : (0 : Fin 4) ≠ 3) (hp (param.injective he))

private theorem lowerEstimate (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    ∃ L : ℕ, SquareFreePathSystem n L ∧ n ≤ (64 * L) ^ 4 := by
  have hex : ∃ m : ℕ, n ≤ (2 ^ m) ^ 4 := by
    refine ⟨n, (Nat.lt_two_pow_self (n := n)).le.trans ?_⟩
    calc
      2 ^ n = (2 ^ n) ^ 1 := by simp
      _ ≤ (2 ^ n) ^ 4 := pow_le_pow_right₀ (Nat.one_le_pow n 2 (by decide)) (by decide)
  let m := Nat.find hex
  let q := 2 ^ m
  have hnq : n ≤ q ^ 4 := Nat.find_spec hex
  have hm : m ≠ 0 := by
    intro he
    simp [q, he] at hnq
    omega
  have hprev : ¬ n ≤ (2 ^ (m - 1)) ^ 4 :=
    Nat.find_min hex (show m - 1 < m by omega)
  have hqprev : q = 2 * 2 ^ (m - 1) := by
    change 2 ^ m = 2 * 2 ^ (m - 1)
    rw [Nat.mul_comm, Nat.two_pow_pred_mul_two (by omega : 0 < m)]
  have hq4 : q ^ 4 < 16 * n := by
    rw [hqprev, mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hprev) (by decide)
  have hq : 32 ≤ q := by
    by_contra! hbad
    have h := Nat.pow_le_pow_left (show q ≤ 31 by omega) 4
    norm_num at h
    omega
  have hqpos : 0 < q := by omega
  let k := n / q ^ 3
  have hkq : k ≤ q := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < q ^ 3)).2
    have hpow : q ^ 4 = q * q ^ 3 := by ring
    rw [hpow] at hnq
    change n < (q + 1) * q ^ 3
    rw [Nat.add_mul, Nat.one_mul]
    have hpos : 0 < q ^ 3 := by positivity
    omega
  have hkpoints : k * q ^ 3 ≤ n := Nat.div_mul_le_self _ _
  have hklt : n < (k + 1) * q ^ 3 := by
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < q ^ 3)).1 (Nat.lt_succ_self k)
  have hqk : q < 16 * (k + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := q ^ 3)
    calc
      q * q ^ 3 = q ^ 4 := by ring
      _ < 16 * n := hq4
      _ < (16 * (k + 1)) * q ^ 3 := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hklt (by decide)
  have hk : 2 ≤ k := by omega
  let L := k - 1
  have hL : L + 1 = k := by dsimp [L]; omega
  have hqL : q ≤ 64 * L := by dsimp [L]; omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = q :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 m hm)
  refine ⟨L, ?_, hnq.trans (Nat.pow_le_pow_left hqL _)⟩
  apply fieldConstruction (K := K)
  · dsimp [L]; omega
  · rw [hK, hL]; exact hkq
  · rw [hK, hL]; exact hkpoints
  · rwa [hK]

theorem OMA.solution : type_of% @OMA.S_mo_277383.main :=
  ⟨upperEstimate, lowerEstimate⟩
