import OMAStatements.S_mo_203957

namespace OMA.R_mo_203957_R1

open Encodable Primrec

/-- The nonnegative part of an integer, in the standard zigzag encoding. -/
private def positive : ℤ → ℕ
  | .ofNat n => n
  | .negSucc _ => 0

/-- The magnitude of the negative part of an integer. -/
private def negative : ℤ → ℕ
  | .ofNat _ => 0
  | .negSucc n => n + 1

private theorem encoding_ofNat (n : ℕ) : encode (Int.ofNat n) = 2 * n := rfl

private theorem encoding_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := rfl

private theorem positive_primrec : Primrec positive := by
  refine (Primrec.cond (Primrec.nat_bodd.comp Primrec.encode) (Primrec.const 0)
    (Primrec.nat_div2.comp Primrec.encode)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    have he : encode (n : ℤ) = 2 * n := encoding_ofNat n
    simp [he, positive, Nat.div2_val]
  | negSucc n => simp [encoding_negSucc, positive]

private theorem negative_primrec : Primrec negative := by
  refine (Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
    (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode)) (Primrec.const 0)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    have he : encode (n : ℤ) = 2 * n := encoding_ofNat n
    simp [he, negative]
  | negSucc n => simp [encoding_negSucc, negative, Nat.div2_val]

private theorem natAbs_primrec : Primrec Int.natAbs := by
  refine (Primrec.nat_add.comp positive_primrec negative_primrec).of_eq ?_
  intro z
  cases z <;> simp [positive, negative]

private theorem cube_primrec : Primrec (fun n : ℕ => n ^ 3) := by
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) Primrec.id).of_eq
    (fun _ => by simp only [id_eq, pow_succ, pow_zero, one_mul])

private theorem signed_cube (z : ℤ) :
    (positive z : ℤ) ^ 3 - (negative z : ℤ) ^ 3 = z ^ 3 := by
  cases z <;> simp [positive, negative, Int.negSucc_eq] <;> ring

private theorem signed_value (z : ℤ) : (positive z : ℤ) - (negative z : ℤ) = z := by
  cases z <;> simp [positive, negative, Int.negSucc_eq, add_comm]

private theorem cube_equation_primrec :
    PrimrecRel (fun z (p : ℤ × ℤ × ℤ) => p.1 ^ 3 + p.2.1 ^ 3 + z ^ 3 = p.2.2) := by
  have posCube := cube_primrec.comp positive_primrec
  have negCube := cube_primrec.comp negative_primrec
  have leftSide : Primrec (fun p : ℤ × (ℤ × ℤ × ℤ) =>
      positive p.2.1 ^ 3 + positive p.2.2.1 ^ 3 + positive p.1 ^ 3 + negative p.2.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (posCube.comp (Primrec.fst.comp Primrec.snd))
        (posCube.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (posCube.comp Primrec.fst))
      (negative_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have rightSide : Primrec (fun p : ℤ × (ℤ × ℤ × ℤ) =>
      negative p.2.1 ^ 3 + negative p.2.2.1 ^ 3 + negative p.1 ^ 3 + positive p.2.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (negCube.comp (Primrec.fst.comp Primrec.snd))
        (negCube.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (negCube.comp Primrec.fst))
      (positive_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine PrimrecPred.of_eq (Primrec.eq.comp leftSide rightSide) ?_
  rintro ⟨z, x, y, c⟩
  dsimp
  have hsx := signed_cube x
  have hsy := signed_cube y
  have hsz := signed_cube z
  have hsc := signed_value c
  constructor
  · intro h
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at h'
    omega
  · intro h
    have h' : (positive x : ℤ) ^ 3 + (positive y : ℤ) ^ 3 + (positive z : ℤ) ^ 3 + negative c =
        (negative x : ℤ) ^ 3 + (negative y : ℤ) ^ 3 + (negative z : ℤ) ^ 3 + positive c := by omega
    exact_mod_cast h'

private theorem finite_search_primrec :
    PrimrecPred (fun p : List ℤ × ℤ =>
      ∃ x ∈ p.1, ∃ y ∈ p.1, ∃ z ∈ p.1, x ^ 3 + y ^ 3 + z ^ 3 = p.2) := by
  have hz := cube_equation_primrec.exists_mem_list
  have hyCore : PrimrecRel (fun y (p : List ℤ × ℤ × ℤ) =>
      ∃ z ∈ p.1, p.2.1 ^ 3 + y ^ 3 + z ^ 3 = p.2.2) :=
    hz.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hy : PrimrecPred (fun p : List ℤ × ℤ × ℤ =>
      ∃ y ∈ p.1, ∃ z ∈ p.1, p.2.1 ^ 3 + y ^ 3 + z ^ 3 = p.2.2) :=
    hyCore.exists_mem_list.comp Primrec.fst Primrec.id
  have hxCore : PrimrecRel (fun x (p : List ℤ × ℤ) =>
      ∃ y ∈ p.1, ∃ z ∈ p.1, x ^ 3 + y ^ 3 + z ^ 3 = p.2) :=
    hy.comp ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  exact hxCore.exists_mem_list.comp Primrec.fst Primrec.id

private theorem cube_residue (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have he : x % 9 ≡ x [ZMOD 9] := by simp [Int.ModEq]
  have hp : (x % 9) ^ 3 % 9 = x ^ 3 % 9 := he.pow 3
  rw [← hp]
  have hl : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have hu : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (x % 9) <;> decide

private theorem admissible {x y z c : ℤ} (h : x ^ 3 + y ^ 3 + z ^ 3 = c) :
    c % 9 ≠ 4 ∧ c % 9 ≠ 5 := by
  rw [← h, Int.add_emod (x ^ 3 + y ^ 3) (z ^ 3) 9, Int.add_emod (x ^ 3) (y ^ 3) 9]
  rcases cube_residue x with h₀ | h₀ | h₀ <;>
    rcases cube_residue y with h₁ | h₁ | h₁ <;>
    rcases cube_residue z with h₂ | h₂ | h₂ <;>
    rw [h₀, h₁, h₂] <;> decide

private theorem addend_bound {x y : ℤ} (hs : x + y ≠ 0) :
    |x| ≤ 2 * |x ^ 3 + y ^ 3| + 1 ∧ |y| ≤ 2 * |x ^ 3 + y ^ 3| + 1 := by
  let q := x ^ 2 - x * y + y ^ 2
  have hx : x ^ 2 ≤ 2 * q := by dsimp [q]; nlinarith [sq_nonneg (x - y), sq_nonneg y]
  have hy : y ^ 2 ≤ 2 * q := by dsimp [q]; nlinarith [sq_nonneg (x - y), sq_nonneg x]
  have hq : 0 ≤ q := by nlinarith [sq_nonneg x]
  have hsum : 1 ≤ |x + y| := by
    have := abs_pos.mpr hs
    omega
  have hprod : |x ^ 3 + y ^ 3| = |x + y| * q := by
    rw [show x ^ 3 + y ^ 3 = (x + y) * q by dsimp [q]; ring, abs_mul, abs_of_nonneg hq]
  have hq' : q ≤ |x ^ 3 + y ^ 3| := by
    rw [hprod]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum hq
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]

private theorem complete_box {c z : ℤ} {B : ℕ} (hz : z.natAbs ≤ B)
    (h : ∃ x y : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c) :
    ∃ x y : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c ∧
      x.natAbs ≤ 2 * (c.natAbs + B ^ 3) + B + 1 ∧
      y.natAbs ≤ 2 * (c.natAbs + B ^ 3) + B + 1 := by
  obtain ⟨x, y, h⟩ := h
  by_cases hs : x + y = 0
  · have he : y = -x := by omega
    refine ⟨0, 0, ?_, by simp, by simp⟩
    have hcancel : x ^ 3 + (-x) ^ 3 = 0 := by ring
    simpa [he, hcancel] using h
  have hsum : x ^ 3 + y ^ 3 = c - z ^ 3 := by omega
  have hz' : |z| ≤ (B : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz
  have hpow : |z ^ 3| ≤ (B : ℤ) ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz' _
  have hlimit : |x ^ 3 + y ^ 3| ≤ |c| + (B : ℤ) ^ 3 := by
    rw [hsum]
    exact (abs_sub_le c 0 (z ^ 3)).trans (by simpa [abs_neg] using add_le_add_left hpow |c|)
  obtain ⟨hx, hy⟩ := addend_bound hs
  refine ⟨x, y, h, ?_, ?_⟩
  · have hcast : |x| ≤ 2 * (|c| + (B : ℤ) ^ 3) + (B : ℤ) + 1 := by
      have hB : 0 ≤ (B : ℤ) := by positivity
      omega
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hcast
    exact_mod_cast hcast
  · have hcast : |y| ≤ 2 * (|c| + (B : ℤ) ^ 3) + (B : ℤ) + 1 := by
      have hB : 0 ≤ (B : ℤ) := by positivity
      omega
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hcast
    exact_mod_cast hcast

private theorem encoding_lt {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : encode z < 2 * N + 1 := by
  cases z with
  | ofNat n => rw [encoding_ofNat]; change n ≤ N at h; omega
  | negSucc n => rw [encoding_negSucc]; change n + 1 ≤ N at h; omega

/-- Effective bounds for one coordinate when the target is a multiple of three. -/
def H1 : Prop :=
  ∃ B : ℤ → ℕ, Computable B ∧ ∀ c : ℤ, c % 3 = 0 →
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c) →
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c ∧ z.natAbs ≤ B c

/-- Effective bounds for one coordinate in the remaining admissible residue classes. -/
def H2 : Prop :=
  ∃ B : ℤ → ℕ, Computable B ∧ ∀ c : ℤ, c % 3 ≠ 0 → c % 9 ≠ 4 → c % 9 ≠ 5 →
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c) →
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c ∧ z.natAbs ≤ B c

/-- A computably bounded third coordinate suffices for a finite decision procedure. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_203957.main := by
  rintro ⟨B₀, hB₀, h₀⟩ ⟨B₁, hB₁, h₁⟩
  let B (c : ℤ) := B₀ c + B₁ c
  let N (c : ℤ) := 2 * (c.natAbs + B c ^ 3) + B c + 1
  let candidates (c : ℤ) := (List.range (2 * N c + 1)).map (Denumerable.ofNat ℤ)
  have hB : Computable B := Primrec.nat_add.to_comp.comp hB₀ hB₁
  have hN : Computable N :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_add.to_comp.comp natAbs_primrec.to_comp (cube_primrec.to_comp.comp hB))) hB)
      (Computable.const 1)
  have hCandidates : Computable candidates :=
    (Primrec.list_map Primrec.id ((Primrec.ofNat ℤ).comp Primrec.snd).to₂).to_comp.comp
      (Primrec.list_range.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hN) (Computable.const 1)))
  have hmem (c z : ℤ) (h : z.natAbs ≤ N c) : z ∈ candidates c := by
    exact List.mem_map.mpr ⟨encode z, List.mem_range.mpr (encoding_lt h),
      Denumerable.ofNat_encode z⟩
  classical
  refine ComputablePred.of_eq (Computable.computablePred
    (finite_search_primrec.decide.to_comp.comp (hCandidates.pair Computable.id))) ?_
  intro c
  constructor
  · rintro ⟨x, _, y, _, z, _, h⟩
    exact ⟨x, y, z, h⟩
  · intro h
    obtain ⟨x, y, z, he, hz⟩ : ∃ x y z : ℤ,
        x ^ 3 + y ^ 3 + z ^ 3 = c ∧ z.natAbs ≤ B c := by
      by_cases hc : c % 3 = 0
      · obtain ⟨x, y, z, he, hz⟩ := h₀ c hc h
        exact ⟨x, y, z, he, hz.trans (Nat.le_add_right _ _)⟩
      · obtain ⟨a, b, d, he⟩ := h
        obtain ⟨h₄, h₅⟩ := admissible he
        obtain ⟨x, y, z, he, hz⟩ := h₁ c hc h₄ h₅ ⟨a, b, d, he⟩
        exact ⟨x, y, z, he, hz.trans (Nat.le_add_left _ _)⟩
    obtain ⟨x', y', he', hx, hy⟩ := complete_box hz ⟨x, y, he⟩
    have hz' : z.natAbs ≤ N c := by dsimp [N]; omega
    exact ⟨x', hmem c x' hx, y', hmem c y' hy, z, hmem c z hz', he'⟩

end OMA.R_mo_203957_R1
