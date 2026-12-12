import OMAStatements.S_mo_378024
import Mathlib

open OMA.S_mo_378024 Finset

namespace OMA.P_mo_378024

lemma bc (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k <;> cases k <;> simp [binom, Nat.choose_succ_succ, *]

lemma fc (n : ℕ) : natFact n = n.factorial := by
  induction n <;> simp [natFact, Nat.factorial_succ, *]

lemma pc (n : ℕ) (f : ℕ → ℕ) : natProd n f = ∏ j ∈ range n, f j := by
  induction n <;> simp [natProd, prod_range_succ, *]

lemma asc (i s : ℕ) : ∏ j ∈ range s, (i + j + 1) = s.factorial * (i+s).choose s := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  congr 1
  funext j
  omega

def rect (r s : ℕ) := (range r) ×ˢ (range s)

lemma hprod (r s d : ℕ) : grassmannH0 r s d =
    ∏ p ∈ rect r s, ((d : ℚ) + p.1 + p.2 + 1) / ((p.1 : ℚ) + p.2 + 1) := by
  simp only [grassmannH0, hookProd, weylNum, pc, Nat.cast_prod, Nat.cast_add, Nat.cast_one,
    rect, prod_product, prod_div_distrib]

lemma hsym (r s d : ℕ) : grassmannH0 r s d = grassmannH0 s r d := by
  simp only [hprod, rect, prod_product]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i _
  congr 1 <;> ring

lemma hzero (r s : ℕ) : grassmannH0 r s 0 = 1 := by
  rw [hprod, ← prod_const_one]
  apply prod_congr rfl
  intro p _
  rw [Nat.cast_zero, zero_add, div_self]
  positivity

lemma honeRow (s d : ℕ) : grassmannH0 1 s d = ((s+d).choose d : ℚ) := by
  simp only [grassmannH0, hookProd, weylNum, natProd, zero_add, add_zero, one_mul]
  rw [pc, pc, prod_range_add_one_eq_factorial, asc, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [Nat.add_comm d s, Nat.choose_symm_add]

lemma hstepRow (i s : ℕ) :
    (∏ j ∈ range s, ((i:ℚ)+j+2)/((i:ℚ)+j+1)) = ((i:ℚ)+s+1)/((i:ℚ)+1) := by
  induction s with
  | zero => simp only [range_zero, prod_empty, Nat.cast_zero, add_zero]; field_simp
  | succ s ih => rw [prod_range_succ, ih, Nat.cast_succ]; field_simp <;> ring

lemma hone (r s : ℕ) : grassmannH0 r s 1 = ((r+s).choose r : ℚ) := by
  induction r with
  | zero => simp [grassmannH0, weylNum, hookProd, natProd]
  | succ r ih =>
    rw [hprod, rect, prod_product, prod_range_succ]
    have he (i j : ℕ) : (↑(1:ℕ) + (i:ℚ) + (j:ℚ) + 1) = i+j+2 := by push_cast; ring
    simp_rw [he, hstepRow]
    have hp : (∏ i ∈ range r, ((i:ℚ)+s+1)/((i:ℚ)+1)) = ((r+s).choose r : ℚ) := by
      rw [← ih, hprod, rect, prod_product]
      simp_rw [he, hstepRow]
    rw [hp, eq_comm, ← mul_div_assoc, eq_div_iff (by positivity)]
    have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.add_one_mul_choose_eq (r+s) r)
    push_cast at h ⊢
    rw [show r+1+s = r+s+1 by omega]
    linear_combination -h

lemma ratio (r s d : ℕ) (hs : 1 ≤ s) :
    grassmannH0 r s (d+1) ≤ grassmannH0 r s d *
      (((d:ℚ)+(r+s).choose r)/((d:ℚ)+1)) := by
  let P := fun r => ∏ i ∈ range r, (((d:ℚ)+i+s+1)/((d:ℚ)+i+1))
  have hR : grassmannH0 r s (d+1) = grassmannH0 r s d * P r := by
    have he (i : ℕ) :
        (∏ j ∈ range s, ((d:ℚ)+i+j+2)/((d:ℚ)+i+j+1)) =
          ((d:ℚ)+i+s+1)/((d:ℚ)+i+1) := by
      simpa only [Nat.cast_add, add_assoc] using hstepRow (d+i) s
    simp only [P, ← he, hprod, rect, ← prod_mul_distrib, prod_product]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    push_cast
    field_simp <;> ring
  rw [hR]
  apply mul_le_mul_of_nonneg_left _ (by unfold grassmannH0; positivity)
  clear hR
  induction r with
  | zero => simp only [P, range_zero, prod_empty, Nat.choose_zero_right, Nat.cast_one]; rw [div_self (by positivity)]
  | succ r ih =>
    have hc : r+1 ≤ (r+s).choose r := by
      rw [← Nat.choose_succ_self_right]
      exact Nat.choose_le_choose _ (by omega)
    have he := congrArg (fun n : ℕ => (n : ℚ)) (Nat.add_one_mul_choose_eq (r+s) r)
    rw [show r+1+s=r+s+1 by omega]
    push_cast at he
    simp only [P, prod_range_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    let C : ℚ := (r+s).choose r
    let B : ℚ := (r+s+1).choose (r+1)
    change ((d+C)/(d+1))*((d+r+s+1)/(d+r+1)) ≤ (d+B)/(d+1)
    have he' : ((r:ℚ)+s+1)*C = B*(r+1) := he
    have hc' : (r:ℚ)+1 ≤ C := by dsimp [C]; exact_mod_cast hc
    have h : C+(s:ℚ) ≤ B := by
      apply (le_of_mul_le_mul_right · (show 0 < (r:ℚ)+1 by positivity))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) s) (sub_nonneg.mpr hc')]
    have h1 : 0 < (d:ℚ)+1 := by positivity
    have h2 : 0 < (d:ℚ)+r+1 := by positivity
    have hg : ((d:ℚ)+C)*(d+r+s+1) ≤ (d+B)*(d+r+1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (sub_nonneg.mpr h)]
    rw [div_mul_div_comm, le_div_iff₀ h1, div_mul_eq_mul_div, div_le_iff₀ (mul_pos h1 h2)]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right hg h1.le

lemma ambient (r s d : ℕ) (hs : 1 ≤ s) :
    grassmannH0 r s d ≤ (((r+s).choose r+d-1).choose d : ℚ) := by
  let c := (r+s).choose r
  change _ ≤ ((c+d-1).choose d : ℚ)
  have hc : 0 < c := Nat.choose_pos (by omega)
  induction d with
  | zero => simp [hzero]
  | succ d ih =>
    have hr := ratio r s d hs
    change _ ≤ _ * (((d:ℚ)+c)/((d:ℚ)+1)) at hr
    refine hr.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_)
    have h := congrArg (fun n : ℕ => (n : ℚ))
      (Nat.add_one_mul_choose_eq (c+d-1) d)
    rw [show c+d-1+1=c+d by omega] at h
    rw [show c+(d+1)-1=c+d by omega]
    push_cast at h
    have hD : (d:ℚ)+1 ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hD]
    linarith

lemma factRow (s : ℕ) : natProd s (fun j => 0+j+1) = s.factorial := by
  simp [pc]

lemma degsym (r s : ℕ) : grassmannDeg r s = grassmannDeg s r := by
  unfold grassmannDeg hookProd
  rw [mul_comm r s]
  congr 1
  simp only [pc]
  rw [prod_comm]
  simp_rw [add_comm _ (_ : ℕ)] <;> try rfl

lemma degone (s : ℕ) : grassmannDeg 1 s = 1 := by
  simp [grassmannDeg, hookProd, natProd, pc, fc, Nat.factorial_ne_zero]

lemma catal (s : ℕ) : grassmannDeg 2 s * (s+1 : ℚ) = ((2*s).choose s : ℚ) := by
  simp only [grassmannDeg, hookProd, natProd, one_mul, factRow, fc]
  rw [pc]
  have he : (∏ j ∈ range s, (1+j+1)) = (s+1).factorial := by
    rw [asc, Nat.factorial_succ, Nat.add_comm 1 s, Nat.choose_succ_self_right, mul_comm]
  rw [he, Nat.factorial_succ]
  have h := congrArg (fun n : ℕ => (n : ℚ))
    (Nat.choose_mul_factorial_mul_factorial (n := 2*s) (k := s) (by omega))
  rw [show 2*s-s=s by omega] at h
  push_cast at h ⊢
  field_simp
  linear_combination -h

lemma degfact (r s : ℕ) : grassmannDeg r s ≤ (natFact (r*s) : ℚ) := by
  have aux (n : ℕ) (f : ℕ → ℕ) (h : ∀ i, 0 < f i) : 0 < natProd n f := by
    induction n <;> simp [natProd, Nat.mul_pos, *]
  have hp : 0 < hookProd r s := aux _ _ fun i => aux _ _ fun j => by omega
  apply div_le_self (by positivity)
  exact_mod_cast hp

lemma central (m : ℕ) : 2^m ≤ (2*m).choose m := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos m)
  rw [show 2*m=m+m by omega, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one]
  calc
    _ = (∏ j ∈ range m, ((j+1)*2)) := by rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ _ := prod_le_prod' fun j hj => by have := mem_range.mp hj; nlinarith

lemma cube (m : ℕ) (hm : 10 ≤ m) : m^3 < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ)]
    refine (show (m+1)^3 ≤ m^3*2 by
      have h2 := Nat.mul_le_mul_right m hm
      have h3 := Nat.mul_le_mul_right (m*m) hm
      nlinarith).trans_lt (by omega)

lemma square (m : ℕ) (hm : 10 ≤ m) : m*m < 3^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (3:ℕ)]
    exact (show (m+1)*(m+1) ≤ m*m*3 by nlinarith).trans_lt (by omega)

lemma catmid (m : ℕ) (hm : 1 ≤ m) :
    cataneseLambda (2*m-1) (m-1) 1 = (2*m).choose m-1 := by
  simp [cataneseLambda, bc, show 2*m-1+1=2*m by omega, show m-1+1=m by omega]

end OMA.P_mo_378024

open OMA.P_mo_378024

theorem OMA.solution : type_of% @OMA.S_mo_378024.main := by
  simp only [bc]
  refine ⟨⟨hsym, hzero, hone, honeRow, fun r d => (hsym r 1 d).trans (honeRow r d), by norm_num [grassmannH0, grassmannDeg, weylNum, hookProd, natProd, natFact]⟩,
    ⟨fun r s d _ hs => ambient r s d hs, ?_, ?_⟩,
    ⟨degsym, degone, fun r => (degsym r 1).trans (degone r), catal, by norm_num [grassmannH0, grassmannDeg, weylNum, hookProd, natProd, natFact]⟩,
    ⟨?_, degfact, ?_⟩, ⟨fun m _ => central m, ?_, ?_⟩⟩
  · intro n k d hk
    have hs : k+1+(n-k)=n+1 := by omega
    have hc : (n+1).choose (k+1) = (n+1).choose (n-k) := Nat.choose_symm_of_eq_add hs.symm
    have hp : 0 < ((n+1).choose (n-k)+d).choose d := Nat.choose_pos (by omega)
    have ha := ambient (k+1) (n-k) d (by omega)
    rw [hs, hc] at ha
    have hb := Nat.choose_le_choose d (Nat.sub_le ((n+1).choose (n-k)+d) 1)
    unfold pluckerLambda
    rw [bc, bc]
    exact ha.trans (by exact_mod_cast (show _ ≤ _ by omega : _ ≤ _))
  · intro n k hk
    have hs : n+1=k+1+(n-k) := by omega
    simp [cataneseLambda, sharpPluckerLambda, bc, Nat.choose_symm_of_eq_add hs]
  · intro s
    have h := catal s
    have hb := Nat.choose_le_two_pow (2*s) s
    rw [pow_mul] at hb
    have hh : ((2*s).choose s : ℚ) ≤ 4^s := by exact_mod_cast hb
    have hd : 0 ≤ grassmannDeg 2 s := by unfold grassmannDeg; positivity
    nlinarith [mul_nonneg hd (Nat.cast_nonneg (α := ℚ) s)]
  · intro r s
    rw [fc]
    exact_mod_cast Nat.factorial_le_pow (r*s)
  · intro m hm
    rw [catmid m hm]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (central m) 1)
  · intro m hm
    rw [catmid m (by omega)]
    have h : (m*m)^(m*m) < 3^((2*m).choose m-1) := calc
      _ < (3^m)^(m*m) := Nat.pow_lt_pow_left (square m hm) (by positivity)
      _ = 3^(m^3) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := cube m hm; have := central m; omega)
    apply (degfact m m).trans_lt
    rw [fc]
    exact_mod_cast (Nat.factorial_le_pow (m*m)).trans_lt h
