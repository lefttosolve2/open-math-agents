import OMAStatements.S_oeis_a224067

/-! An explicit infinite family of exceptional positive indices.
Uses: Jon Perry's twelve-cycle in OEIS A224067; @Aryan-Poonacha's target definitions
and suggestion to use the cycle; Mathlib factorization and cardinality lemmas.
The geometric preimage family and complete infinitude argument are original here. -/
open Function


namespace Perry
open OMA.S_oeis_a224067
lemma strip (v:ℤ) (k:ℕ) (hv:¬(2:ℕ)∣v.natAbs) : oddPart (v*2^k)=v := by
  have hv0:v.natAbs ≠ 0 := by intro h;exact hv (by simp [h])
  have hh:(v*2^k).natAbs=v.natAbs*2^k := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    norm_num
  have hfac:(v*2^k).natAbs.factorization 2=k := by
    rw [hh,Nat.factorization_mul hv0 (pow_ne_zero k (by decide)),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hv,Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  rw [oddPart,hfac,mul_comm v (2^k)]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero k (by decide))
lemma opn122 : oddPart (-122:ℤ)=-61 := by
  have h:(-122:ℤ)=(-61:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (-61) 1 (by norm_num)
lemma op4 : oddPart (4:ℤ)=1 := by
  have h:(4:ℤ)=(1:ℤ)*2^2 := by norm_num
  rw [h]
  exact strip (1) 2 (by norm_num)
lemma opn2 : oddPart (-2:ℤ)=-1 := by
  have h:(-2:ℤ)=(-1:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (-1) 1 (by norm_num)
lemma opn182 : oddPart (-182:ℤ)=-91 := by
  have h:(-182:ℤ)=(-91:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (-91) 1 (by norm_num)
lemma op274 : oddPart (274:ℤ)=137 := by
  have h:(274:ℤ)=(137:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (137) 1 (by norm_num)
lemma op412 : oddPart (412:ℤ)=103 := by
  have h:(412:ℤ)=(103:ℤ)*2^2 := by norm_num
  rw [h]
  exact strip (103) 2 (by norm_num)
lemma opn308 : oddPart (-308:ℤ)=-77 := by
  have h:(-308:ℤ)=(-77:ℤ)*2^2 := by norm_num
  rw [h]
  exact strip (-77) 2 (by norm_num)
lemma opn230 : oddPart (-230:ℤ)=-115 := by
  have h:(-230:ℤ)=(-115:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (-115) 1 (by norm_num)
lemma op346 : oddPart (346:ℤ)=173 := by
  have h:(346:ℤ)=(173:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (173) 1 (by norm_num)
lemma op520 : oddPart (520:ℤ)=65 := by
  have h:(520:ℤ)=(65:ℤ)*2^3 := by norm_num
  rw [h]
  exact strip (65) 3 (by norm_num)
lemma opn194 : oddPart (-194:ℤ)=-97 := by
  have h:(-194:ℤ)=(-97:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (-97) 1 (by norm_num)
lemma opn290 : oddPart (-290:ℤ)=-145 := by
  have h:(-290:ℤ)=(-145:ℤ)*2^1 := by norm_num
  rw [h]
  exact strip (-145) 1 (by norm_num)
lemma op436 : oddPart (436:ℤ)=109 := by
  have h:(436:ℤ)=(109:ℤ)*2^2 := by norm_num
  rw [h]
  exact strip (109) 2 (by norm_num)
lemma op328 : oddPart (328:ℤ)=41 := by
  have h:(328:ℤ)=(41:ℤ)*2^3 := by norm_num
  rw [h]
  exact strip (41) 3 (by norm_num)
def cycle : Finset (ℤ×ℤ) := {(1,41), (-61,1), (-1,-91), (137,-1), (1,103), (-77,1), (-1,-115), (173,-1), (1,65), (-97,1), (-1,-145), (109,-1)}
lemma target_not_cycle : (1,1)∉cycle := by norm_num [cycle]
lemma cycle_closed {z:ℤ×ℤ} (hz:z∈cycle) : step z∈cycle := by
  simp only [cycle,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [step,cycle,opn122,op4,opn2,opn182,op274,op412,opn308,opn230,op346,op520,opn194,opn290,op436,op328]
lemma iterate_mem {z:ℤ×ℤ} (hz:z∈cycle) (k:ℕ) : (step^[k]) z∈cycle := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply'];exact cycle_closed ih

def S : ℕ→ℕ | 0=>0 | k+1=>4*S k+1
def n (k:ℕ):ℕ := 21+61*S k
lemma S_eq (k:ℕ) : 3*S k+1=4^k := by
  induction k with
  | zero => norm_num [S]
  | succ k ih => simp only [S,pow_succ];nlinarith
lemma n_pos (k:ℕ) : 0 < n k := by dsimp [n];omega
lemma n_mono : StrictMono n := by
  apply strictMono_nat_of_lt_succ
  intro k
  dsimp [n,S]
  omega
lemma first_step (k:ℕ) : step (1,2*(n k:ℤ)-1)=(-61,1) := by
  have hi:(3:ℤ)*(S k:ℤ)+1=4^k := by exact_mod_cast S_eq k
  have hp:(2:ℤ)^(2*k+1)=2*(4:ℤ)^k := by simp [pow_add,pow_mul];ring
  have he:1-3*(2*(n k:ℤ)-1)=(-61:ℤ)*2^(2*k+1) := by
    dsimp [n]
    push_cast
    rw [hp]
    nlinarith [hi]
  dsimp [step]
  rw [he,strip (-61) (2*k+1) (by norm_num)]
  norm_num [op4]
lemma never_hits (k:ℕ) : ¬∃ j:ℕ,(step^[j]) (1,2*(n k:ℤ)-1)=(1,1) := by
  rintro ⟨j,hj⟩
  cases j with
  | zero =>
    have hn:(21:ℤ) ≤ (n k:ℤ) := by exact_mod_cast (show 21 ≤ n k by dsimp [n];omega)
    have hh:=congrArg Prod.snd hj
    simp only [Function.iterate_zero_apply] at hh
    nlinarith
  | succ j =>
    rw [Function.iterate_succ_apply,first_step] at hj
    have hm:=iterate_mem (z:=(-61,1)) (by norm_num [cycle]) j
    rw [hj] at hm
    exact target_not_cycle hm
lemma a_zero (k:ℕ) : a (n k:ℤ)=0 := by
  classical
  simp only [a,dif_neg (never_hits k)]
lemma whole : Cardinal.mk {m:ℕ // 0 < m ∧ a (m:ℤ)=0}=Cardinal.mk ℕ := by
  let f:ℕ→{m:ℕ // 0 < m ∧ a (m:ℤ)=0}:=fun k=>⟨n k,n_pos k,a_zero k⟩
  have hf:Function.Injective f:=fun i j h=>n_mono.injective (congrArg Subtype.val h)
  letI:Infinite {m:ℕ // 0 < m ∧ a (m:ℤ)=0}:=Infinite.of_injective f hf
  exact (Cardinal.mk_eq_aleph0 _).trans (Cardinal.mk_eq_aleph0 ℕ).symm
end Perry

theorem OMA.solution : type_of% @OMA.S_oeis_a224067.main := by
  exact Perry.whole
