import OMAStatements.S_mo_442684

namespace OMA.S_mo_442684Aux

open OMA.S_mo_442684

def dl (n : ℕ) : List ℕ := (List.range (n + 1)).filter fun d => decide (0 < d) && (n % d == 0)

def sqb (n : ℕ) : Bool :=
  (dl n).any fun a => (dl n).any fun b => decide (a < b) && (List.range 19).any fun r => r * r == a + b

def pb (n : ℕ) : Bool :=
  (List.range n).all fun m => !(decide (0 < m) && (n % m == 0) && sqb m)

lemma mem_dl (n d : ℕ) (hn : 0 < n) : d ∈ dl n ↔ d ∈ n.divisors := by
  unfold dl
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Nat.mem_divisors]
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h, hn.ne'⟩
  · rintro ⟨h, -⟩
    exact ⟨by have := Nat.le_of_dvd hn h; omega, Nat.pos_of_dvd_of_pos h hn, Nat.mod_eq_zero_of_dvd h⟩

lemma sqSum_iff (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 160) : SqSum n ↔ sqb n = true := by
  unfold SqSum sqb
  simp only [List.any_eq_true, mem_dl n _ hn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hab, r, hr⟩
    have hal := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ha)
    have hbl := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hb)
    have hr18 : r < 19 := by
      by_contra hc
      have : 19 * 19 ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨a, ha, b, hb, hab, r, hr18, by rw [hr]⟩
  · rintro ⟨a, ha, b, hb, hab, r, -, h⟩
    exact ⟨a, ha, b, hb, hab, r, h.symm⟩

lemma pb_iff (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 160) : pb n = true ↔ ∀ m ∈ n.properDivisors, ¬ SqSum m := by
  unfold pb
  rw [List.all_eq_true]
  constructor
  · intro h m hm hs
    rw [Nat.mem_properDivisors] at hm
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm.1 hn
    have hs' := (sqSum_iff m hmpos (by have := Nat.le_of_dvd hn hm.1; omega)).1 hs
    have := h m (List.mem_range.2 hm.2)
    simp [hmpos, Nat.mod_eq_zero_of_dvd hm.1, hs'] at this
  · intro h m hm
    have hm' := List.mem_range.1 hm
    simp only [Bool.not_eq_true', Bool.not_and, Bool.or_eq_true, Bool.not_eq_true']
    by_cases h0 : 0 < m
    · by_cases hd : n % m = 0
      · have hmd : m ∈ n.properDivisors := Nat.mem_properDivisors.2 ⟨Nat.dvd_of_mod_eq_zero hd, hm'⟩
        have := h m hmd
        rw [sqSum_iff m h0 (by omega)] at this
        simp_all
      · simp [hd]
    · simp [h0]

end OMA.S_mo_442684Aux

open OMA.S_mo_442684 OMA.S_mo_442684Aux in
theorem OMA.solution : type_of% @OMA.S_mo_442684.main := by
  have key : (List.range 161).all (fun n => decide (n < 1) ||
      (decide ((sqb n = true ∧ pb n = true) ↔
        n ∈ [3, 8, 14, 20, 34, 35, 46, 55, 62, 94, 95, 130, 142, 143, 155, 158]))) = true := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [sqSum_iff 6 (by norm_num) (by norm_num)]; decide +kernel
  · rw [sqSum_iff 10 (by norm_num) (by norm_num)]; decide +kernel
  · intro n h1 h2
    have := List.all_eq_true.1 key n (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · rw [← h, sqSum_iff n (by omega) h2, pb_iff n (by omega) h2]
