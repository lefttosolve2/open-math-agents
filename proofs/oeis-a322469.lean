import OMAStatements.S_oeis_a322469

/-! Positions of the persistent minima in Fischer's sequence, OEIS A322469.
The repeated divisions by three determine each row length. Grouping the rows by
their index modulo nine identifies the penultimate entry of the power row.
Scaling the division routine by two gives the lower bound on every later entry. -/

namespace OMA.A322469
open OMA.S_oeis_a322469 Finset

private theorem v_mul {u v : ℕ} (hu : u≠0) (hv : v≠0) :
    (u*v).factorization 3=u.factorization 3+v.factorization 3 := by
  rw [Nat.factorization_mul hu hv,Finsupp.add_apply]

theorem run_length (x : ℕ) (hx : 0<x) : (run x).length=2*x.factorization 3+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [run]
    split
    next h =>
      obtain ⟨w,hw⟩ := h.2
      have hw0 : 0<w := by omega
      have div : x/3=w := by omega
      simp only [List.length_cons,div,ih (2*w) (by omega) (by omega)]
      rw [hw,v_mul (by decide) hw0.ne', v_mul (by decide) hw0.ne']
      have v2 : (2:ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      have v3 : (3:ℕ).factorization 3=1 := Nat.prime_three.factorization_self
      omega
    next h =>
      have nd : ¬3∣x := fun d => h ⟨hx,d⟩
      simp [Nat.factorization_eq_zero_of_not_dvd nd]

def prefixV (n : ℕ) := ∑ i ∈ range n,(4*i+3).factorization 3

theorem prefix_length (n : ℕ) : (rows n).length=n+2*prefixV n := by
  induction n with
  | zero => simp [rows,prefixV]
  | succ n ih =>
    rw [rows,List.length_append,ih,row,run_length _ (by omega)]
    simp only [prefixV,sum_range_succ]
    omega

private theorem v0 (i : ℕ) : (4*(9*i)+3).factorization 3=1 := by
  rw [show 4*(9*i)+3=3*(12*i+1) by ring,v_mul (by decide) (by omega),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣12*i+1)]
  simp [Nat.prime_three.factorization_self]

private theorem v3 (i : ℕ) : (4*(9*i+3)+3).factorization 3=1 := by
  rw [show 4*(9*i+3)+3=3*(12*i+5) by ring,v_mul (by decide) (by omega),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣12*i+5)]
  simp [Nat.prime_three.factorization_self]

private theorem v6 (i : ℕ) : (4*(9*i+6)+3).factorization 3=2+(4*i+3).factorization 3 := by
  rw [show 4*(9*i+6)+3=9*(4*i+3) by ring,v_mul (by decide) (by omega),
    show (9:ℕ).factorization 3=2 by
      change (3^2).factorization 3=2
      rw [Nat.factorization_pow_self Nat.prime_three]]

private theorem six_step (i : ℕ) : prefixV (9*i+6)=prefixV (9*i)+2 := by
  simp only [prefixV,sum_range_succ]
  rw [v0 i, v3 i]
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣4*(9*i+1)+3),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣4*(9*i+2)+3),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣4*(9*i+4)+3),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣4*(9*i+5)+3)]

private theorem nine_step (i : ℕ) : prefixV (9*(i+1))=prefixV (9*i+6)+2+(4*i+3).factorization 3 := by
  rw [show 9*(i+1)=(9*i+6)+3 by ring]
  simp only [prefixV,sum_range_succ]
  rw [v6 i]
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣4*(9*i+7)+3),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣4*(9*i+8)+3)]
  omega

theorem prefix_nine (i : ℕ) : prefixV (9*i+6)=4*i+2+prefixV i := by
  induction i with
  | zero => simpa [prefixV] using six_step 0
  | succ i ih =>
    rw [six_step,nine_step,ih]
    simp only [prefixV,sum_range_succ]
    omega

def targetRow : ℕ → ℕ
  | 0 => 0
  | k+1 => 9*targetRow k+6

theorem target_start (k : ℕ) : 4*targetRow k+3=3^(2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,←ih,targetRow]
    ring

private theorem target_valuation (k : ℕ) : 2*prefixV (targetRow k)+2*k=targetRow k := by
  induction k with
  | zero => simp [targetRow,prefixV]
  | succ k ih =>
    rw [targetRow,prefix_nine]
    omega

theorem position_length (k : ℕ) : pos k=(rows (targetRow k)).length+(4*k+2) := by
  rw [pos,← target_start k,prefix_length]
  have v := target_valuation k
  omega

def powerIndex (k : ℕ) : ℕ := (3^(2*k+1)-3)/4

private theorem powerIndex_eq (k : ℕ) : powerIndex k=targetRow k := by
  rw [powerIndex,←target_start k]
  omega

theorem powerIndex_start (k : ℕ) : 4*powerIndex k+3=3^(2*k+1) := by
  rw [powerIndex_eq,target_start]

theorem powerIndex_position (k : ℕ) : pos k+1=(rows (powerIndex k+1)).length := by
  rw [powerIndex_eq,position_length,rows,List.length_append,row,run_length _ (by omega),
    target_start,Nat.factorization_pow_self Nat.prime_three]
  omega

end OMA.A322469

namespace OMA.A322469
open OMA.S_oeis_a322469

/-- Multiplying a row by two leaves the successive exact divisions by three
unchanged and doubles every output entry. -/
theorem run_double (x : ℕ) : run (2*x) = (run x).map (2 * ·) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases step : 0 < x ∧ 3 ∣ x
    · have twice : 0 < 2*x ∧ 3 ∣ 2*x := by omega
      rw [run.eq_def (2*x), if_pos twice, run.eq_def x, if_pos step]
      simp only [List.map_cons]
      have div : 2*x/3 = 2*(x/3) := by omega
      rw [div, ih (2*(x/3)) (by omega)]
    · have twice : ¬ (0 < 2*x ∧ 3 ∣ 2*x) := by omega
      rw [run.eq_def (2*x), if_neg twice, run.eq_def x, if_neg step]
      rfl

private theorem run_positive (x : ℕ) (hx : 0 < x) : ∀ y ∈ run x, 0 < y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [run.eq_def]
    split_ifs with step
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      exact ih (2*(x/3)) (by omega) (by omega) y hy
    · simpa using hx

private theorem run_lower_pow (d x : ℕ) (hx : 3^(d+1) ≤ x) :
    ∀ y ∈ run x, 2^d ≤ y := by
  induction d generalizing x with
  | zero =>
    exact run_positive x (by norm_num at hx; omega)
  | succ d ih =>
    have hq : 3^(d+1) ≤ x/3 := by rw [pow_succ] at hx; omega
    have h23 : 2^(d+1) ≤ x/3 :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (d+1)).trans hq
    rw [run.eq_def]
    split_ifs with step
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h23
      rw [run_double] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have := ih (x/3) hq z hz
      rw [pow_succ]
      omega
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      omega

theorem run_lower (k x : ℕ) (hx : 3^(2*k+1) ≤ x) :
    ∀ y ∈ run x, 4^k ≤ y := by
  simpa only [pow_mul, Nat.reducePow] using run_lower_pow (2*k) x hx

private theorem run_power_tail (d : ℕ) :
    ∃ l : List ℕ, run (3^(d+1)) = l ++ [2^d, 2*2^d] := by
  induction d with
  | zero => exact ⟨[3], by decide +kernel⟩
  | succ d ih =>
    obtain ⟨l, hl⟩ := ih
    have step (q : ℕ) (hq : 0 < q) : run (q*3) = q*3 :: q :: run (2*q) := by
      rw [run.eq_def]
      simp [hq]
    rw [pow_succ 3 (d+1), step _ (by positivity), run_double, hl, List.map_append]
    refine ⟨(3^(d+1)*3) :: 3^(d+1) :: l.map (2 * ·), ?_⟩
    simp [pow_succ, Nat.mul_comm]

theorem run_power_last_pair (k : ℕ) :
    ∃ l : List ℕ, run (3^(2*k+1)) = l ++ [4^k, 2*4^k] := by
  simpa only [pow_mul, Nat.reducePow] using run_power_tail (2*k)

end OMA.A322469

namespace OMA.A322469
open OMA.S_oeis_a322469

private theorem rows_long (j : ℕ) : j ≤ (rows j).length := by
  induction j with
  | zero => simp [rows]
  | succ j ih =>
    simp only [rows, List.length_append, row, run_length _ (by omega : 0 < 4*j+3)]
    omega

private theorem follows (i q v : ℕ) (hq : i ≤ q)
    (h : ∀ r, i ≤ r → ∀ y ∈ row r, v ≤ y) :
    ∃ tail : List ℕ, rows q = rows i ++ tail ∧ ∀ y ∈ tail, v ≤ y := by
  induction q,hq using Nat.le_induction with
  | base => exact ⟨[], by simp, by simp⟩
  | succ j hj ih =>
    obtain ⟨tail,ht,hy⟩ := ih
    refine ⟨tail ++ row j, by simp [rows, ht, List.append_assoc], ?_⟩
    intro y hmem
    exact (List.mem_append.mp hmem).elim (hy y) (h j hj y)

theorem at_and_after (k : ℕ) : a (pos k) = 4^k ∧
    ∀ j, pos k ≤ j → 4^k ≤ a j := by
  let i := powerIndex k
  let v := 4^k
  obtain ⟨l,hl⟩ := run_power_last_pair k
  have hrow : row i = l ++ [v, 2*v] := by
    simpa only [row, i, powerIndex_start, v] using hl
  let pref := rows i ++ l
  have hr : rows (i+1) = pref ++ [v, 2*v] := by simp [rows,hrow,pref,List.append_assoc]
  have hp := powerIndex_position k
  change pos k + 1 = (rows (i+1)).length at hp
  rw [hr, List.length_append] at hp
  simp only [List.length_cons, List.length_nil] at hp
  have hpos : pos k = pref.length + 1 := by omega
  have hprefix : i ≤ pref.length := by
    have h := rows_long i
    simp only [pref, List.length_append]
    omega
  have hf (j) (hj : pos k ≤ j) :
      ∃ tail : List ℕ, rows j = pref ++ ([v,2*v] ++ tail) ∧ ∀ y ∈ tail, v ≤ y := by
    obtain ⟨tail, ht, hv⟩ := follows (i+1) j v (by omega) (by
      intro r hir
      apply run_lower
      have hs := powerIndex_start k
      change 4*i+3 = 3^(2*k+1) at hs
      omega)
    exact ⟨tail, by simpa only [hr,List.append_assoc] using ht, hv⟩
  constructor
  · obtain ⟨tail,ht,_⟩ := hf _ le_rfl
    unfold a
    rw [ht, List.getElem?_append_right (by omega)]
    simp [show pos k-1-pref.length=0 by omega, v]
  · intro j hj
    obtain ⟨tail,ht,hv⟩ := hf j hj
    have hjl := rows_long j
    rw [ht,List.length_append] at hjl
    have bound : j-1-pref.length < ([v,2*v] ++ tail).length := by omega
    unfold a
    rw [ht, List.getElem?_append_right (by omega),List.getElem?_eq_getElem bound]
    simp only [Option.getD_some]
    have mem := List.getElem_mem (l := [v,2*v] ++ tail) (n := j-1-pref.length) bound
    rcases List.mem_append.mp mem with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      change v ≤ _
      omega
    · exact hv _ h

end OMA.A322469

theorem OMA.solution : type_of% @OMA.S_oeis_a322469.main := by
  intro k
  obtain ⟨h,g⟩ := OMA.A322469.at_and_after k
  exact ⟨h, fun j hj _ => h ▸ g j hj, g⟩
