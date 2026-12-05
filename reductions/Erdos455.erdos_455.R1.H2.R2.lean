import OMAReductions.R_Erdos455_erdos_455_R1
import Mathlib

/-! A dyadic bound controls the contribution of every long run of equal
gaps in a convex sequence of primes. Thus only the distinct attained
gap values have to be counted in the two residual density problems. -/
-- Credit: @ordinarybob
namespace OMA.R_Erdos455_erdos_455_R1_H2_R2
open Finset Filter
private def gap (q : ℕ → ℕ) (n : ℕ) := q (n+1)-q n
private def fiber (q : ℕ → ℕ) (M d : ℕ) := (range M).filter (fun n => gap q n=d)
private def mult (q : ℕ → ℕ) (M d : ℕ) := (fiber q M d).card

private theorem gap_monotone {q : ℕ → ℕ} (cv : ∀ n, gap q n ≤ gap q (n+1)) :
    Monotone (gap q) := monotone_nat_of_le_succ cv

/-- A run of 2r equal prime gaps forces divisibility of the gap by r, even
if the prime r itself occurs in the sequence. -/
theorem forced {q : ℕ → ℕ} (inc : StrictMono q) (pr : ∀ i, (q i).Prime)
    (cv : ∀ n, gap q n ≤ gap q (n+1)) {M d r : ℕ} (rp : r.Prime)
    (long : 2*r ≤ mult q M d) : r∣d := by
  classical
  let S := fiber q M d
  have sz : 2*r ≤ S.card := long
  have sn : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by have := rp.pos;omega) sz)
  let a := S.min' sn
  let b := S.max' sn
  have ain : a∈S := min'_mem _ _
  have bin : b∈S := max'_mem _ _
  have incl : S⊆Icc a b := fun t ht => mem_Icc.mpr ⟨min'_le _ _ ht, le_max' _ _ ht⟩
  have span := card_le_card incl
  rw [Nat.card_Icc] at span
  have gl : gap q a=d := (mem_filter.mp ain).2
  have gh : gap q b=d := (mem_filter.mp bin).2
  have g (t : ℕ) (ht : t < 2*r) : gap q (a+t)=d := by
    have l := gap_monotone cv (show a ≤ a+t by omega)
    have h := gap_monotone cv (show a+t ≤ b by have := rp.pos; omega)
    omega
  have move (t : ℕ) (ht : t ≤ 2*r) : q (a+t)=q a+t*d := by
    induction t with
    | zero => simp
    | succ t ih =>
      have step := g t (by omega)
      have up := inc (show a+t < (a+t)+1 by omega)
      unfold gap at step
      rw [Nat.succ_mul,←Nat.add_assoc]
      have prev := ih (by omega)
      omega
  by_contra no
  letI : Fact r.Prime := ⟨rp⟩
  have unit : (d:ZMod r)≠0 := (ZMod.natCast_eq_zero_iff d r).not.mpr no
  let z : ZMod r := -(q a:ZMod r)*(d:ZMod r)⁻¹
  let t := z.val
  have lt : t < r := ZMod.val_lt z
  have ct : (t:ZMod r)=z := ZMod.natCast_zmod_val z
  have sol : (q a:ZMod r)+t*d=0 := by rw [ct];dsimp [z];field_simp;ring
  have z1 : r ∣ q (a+t) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [move t (by omega)];push_cast;exact sol
  have z2 : r ∣ q (a+(t+r)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [move (t+r) (by omega)];push_cast;simpa using sol
  have h1 := (pr (a+t)).eq_one_or_self_of_dvd r z1
  have h2 := (pr (a+(t+r))).eq_one_or_self_of_dvd r z2
  have hup := inc (show a+t < a+(t+r) by have :=rp.pos;omega)
  have :=rp.two_le;omega

private def bucket (q : ℕ → ℕ) (M D j : ℕ) :=
  (Ioc 0 D).filter (fun d => 8*2^j ≤ mult q M d ∧ mult q M d < 16*2^j)
private def tail (q : ℕ → ℕ) (M D j : ℕ) : ℚ :=
  ∑ d ∈ (Ioc 0 D).filter (fun d => 8*2^j ≤ mult q M d), (mult q M d:ℚ)
private def mass (q : ℕ → ℕ) (M D j : ℕ) : ℚ :=
  ∑ d ∈ bucket q M D j, (mult q M d:ℚ)

private theorem bucket_bound {q : ℕ → ℕ} (inc : StrictMono q) (pr : ∀ i, (q i).Prime)
    (cv : ∀ n, gap q n ≤ gap q (n+1)) (M D j : ℕ) :
    mass q M D j ≤ (8:ℚ)*D/2^j := by
  let K := 2^j
  have kp : 0 < K := by dsimp [K];positivity
  obtain ⟨r,rp,rl,ru⟩ := Nat.exists_prime_lt_and_le_two_mul K kp.ne'
  obtain ⟨s,sp,sl,su⟩ := Nat.exists_prime_lt_and_le_two_mul (2*K) (by omega)
  have cop : r.Coprime s := (Nat.coprime_primes rp sp).mpr (by omega)
  have sub : bucket q M D j ⊆ (Ioc 0 D).filter (fun d => r*s∣d) := by
    intro d hd
    obtain ⟨inrng,hdlo,_⟩ := mem_filter.mp hd
    change 8*K ≤ mult q M d at hdlo
    exact mem_filter.mpr ⟨inrng,cop.mul_dvd_of_dvd_of_dvd (forced (M:=M) (d:=d) inc pr cv rp (by omega))
      (forced (M:=M) (d:=d) inc pr cv sp (by omega))⟩
  have count := card_le_card sub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at count
  have cD : (bucket q M D j).card*(r*s) ≤ D :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos rp.pos sp.pos)).mp count
  have lr : 2*K*K ≤ r*s := by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul rl.le sl.le
  have bound : (bucket q M D j).card*(2*K*K) ≤ D :=
    (Nat.mul_le_mul_left _ lr).trans cD
  have upper : mass q M D j ≤ (bucket q M D j).card*(16*K:ℕ) := by
    unfold mass
    calc
      _ ≤ ∑ _d ∈ bucket q M D j, ((16*K:ℕ):ℚ) := by
        apply sum_le_sum;intro d hd;exact_mod_cast ((mem_filter.mp hd).2.2).le
      _ = _ := by simp
  have br : ((bucket q M D j).card:ℚ)*(2*(K:ℚ)*K) ≤ D := by exact_mod_cast bound
  have kqr : (0:ℚ)<K := by exact_mod_cast kp
  rw [←show (K:ℚ)=(2:ℚ)^j by simp [K]]
  apply (le_div_iff₀ kqr).mpr
  push_cast at upper
  nlinarith only [mul_le_mul_of_nonneg_right upper kqr.le,br]

private theorem tail_split (q : ℕ → ℕ) (M D j : ℕ) :
    tail q M D j=mass q M D j+tail q M D (j+1) := by
  unfold tail mass bucket
  simp only [Finset.sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [pow_succ]
  by_cases low : 8*2^j ≤ mult q M d
  · by_cases high : 16*2^j ≤ mult q M d
    · have yes : 8*(2^j*2) ≤ mult q M d := by omega
      simp [low,not_lt.mpr high,yes]
    · have no : ¬8*(2^j*2) ≤ mult q M d := by omega
      simp [low,lt_of_not_ge high,no]
  · have no : ¬8*(2^j*2) ≤ mult q M d := by omega
    simp [low,no]

/-- Total occurrences of gap values repeated at least 8*2^j times are
bounded by 16D/2^j, uniformly in the prefix length M. -/
theorem tail_bound {q : ℕ → ℕ} (inc : StrictMono q) (pr : ∀ i,(q i).Prime)
    (cv : ∀ n,gap q n ≤ gap q (n+1)) (M D J : ℕ) :
    tail q M D J ≤ (16:ℚ)*D/2^J := by
  have aux (k j : ℕ) (cap : M < j+k) : tail q M D j ≤ (16:ℚ)*D/2^j := by
    induction k generalizing j with
    | zero =>
      have none : ((Ioc 0 D).filter (fun d => 8*2^j ≤ mult q M d))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro d hd
        have hi := (mem_filter.mp hd).2
        have sz : mult q M d ≤ M := by
          unfold mult fiber;exact (card_filter_le _ _).trans_eq (card_range _)
        have gt : j < 2^j := Nat.lt_two_pow_self
        omega
      simp [tail,none]; positivity
    | succ k ih =>
      have up := ih (j+1) (by omega)
      rw [tail_split]
      calc
        _ ≤ 8*(D:ℚ)/2^j+16*D/2^(j+1) := add_le_add (bucket_bound inc pr cv M D j) up
        _ = _ := by rw [pow_succ];ring
  exact aux (M+1) J (by omega)
private def attained (q : ℕ → ℕ) (M D : ℕ) : Finset ℕ :=
  (Ioc 0 D).filter (fun d => 3∣d ∧ 0 < mult q M d)
private def occurrences (q : ℕ → ℕ) (M D : ℕ) :=
  ((range M).filter (fun i => gap q i ≤ D ∧ 3∣gap q i)).card

private theorem occurrence_bound {q : ℕ → ℕ} (inc : StrictMono q) (M D j : ℕ) :
    (occurrences q M D:ℚ) ≤ (8*2^j:ℕ)*(attained q M D).card+tail q M D j := by
  let A := attained q M D
  let L := 8*2^j
  have eq : occurrences q M D = ∑ d ∈ A, mult q M d := by
    unfold mult fiber
    rw [sum_card_fiberwise_eq_card_filter]
    unfold occurrences
    congr 1
    ext i
    simp only [mem_filter]
    apply and_congr_right
    intro hi
    have gp : 0 < gap q i := Nat.sub_pos_of_lt (inc (show i < i+1 by omega))
    have occurs : 0 < mult q M (gap q i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    simp [A,attained,occurs,gp]
  have eqQ : (occurrences q M D:ℚ) = ∑ d ∈ A, (mult q M d:ℚ) := by exact_mod_cast eq
  rw [eqQ]
  let T := (Ioc 0 D).filter (fun d => L ≤ mult q M d)
  let S := A.filter (fun d => L ≤ mult q M d)
  have sub : S⊆T := by
    intro d hd;obtain ⟨da,hi⟩ := mem_filter.mp hd;exact mem_filter.mpr ⟨(mem_filter.mp da).1,hi⟩
  have hi : (∑ d ∈ S, (mult q M d:ℚ)) ≤ tail q M D j :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
  have aeq : (∑ d ∈ A, (mult q M d:ℚ)) ≤ ∑ d ∈ A, ((L:ℚ)+(if L ≤ mult q M d then (mult q M d:ℚ) else 0)) := by
    apply sum_le_sum;intro d _
    split
    · exact le_add_of_nonneg_left (Nat.cast_nonneg L)
    · rename_i h;simp only [add_zero];exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
  have aa : (∑ d ∈ A, ((L:ℚ)+(if L ≤ mult q M d then (mult q M d:ℚ) else 0))) =
      (L:ℚ)*A.card + ∑ d ∈ S, (mult q M d:ℚ) := by
    rw [sum_add_distrib];simp [S,sum_filter,mul_comm]
  change _ ≤ (L:ℚ)*A.card+_
  rw [aa] at aeq; linarith

private def sparse (sel : ℕ → Prop) [DecidablePred sel] : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q → (∀ n,(q n).Prime ∧ gap q n ≤ gap q (n+1)) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ D : ℕ in atTop, ∀ M : ℕ,
      (((attained q M D).filter sel).card:ℝ) ≤ δ*D

/-- Distinct attained gap values divisible by fifteen. -/
def H1 : Prop := sparse (fun d => 5∣d)
/-- Distinct attained gap values divisible by three but not by five. -/
def H2 : Prop := sparse (fun d => ¬5∣d)

theorem distinct_suffices : H1 → H2 → ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n,(q n).Prime ∧ gap q n ≤ gap q (n+1)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∀ M : ℕ, (occurrences q M D:ℝ) ≤ ε*D := by
  intro h1 h2 q inc pp ε ep
  obtain ⟨J,big⟩ := exists_nat_gt ((32:ℝ)/ε)
  let T : ℝ := 2^J
  have tp : 0 < T := by dsimp [T];positivity
  have nth : J < 2^J := Nat.lt_two_pow_self
  have jt : (J:ℝ) < T := by dsimp [T]; exact_mod_cast nth
  have small : 16/T ≤ ε/2 := by
    apply (div_le_iff₀ tp).mpr
    have b := (div_lt_iff₀ ep).mp (big.trans jt)
    linarith
  let δ := ε/(4*(8*T))
  have dp : 0 < δ := by dsimp [δ];positivity
  filter_upwards [h1 q inc pp δ dp,h2 q inc pp δ dp] with D u v
  intro M
  let a := attained q M D
  have add := Finset.card_filter_add_card_filter_not (s:=a) (fun d => 5∣d)
  have ae : (a.card:ℝ) ≤ 2*(δ*D) := by
    have id : ((a.filter (fun d => 5∣d)).card:ℝ)+((a.filter (fun d => ¬5∣d)).card:ℝ)=a.card := by exact_mod_cast add
    linarith only [id,u M,v M]
  have first := occurrence_bound inc M D J
  have tailb := tail_bound inc (fun n => (pp n).1) (fun n => (pp n).2) M D J
  have qr : (occurrences q M D:ℚ) ≤ ((8*2^J:ℕ):ℚ)*a.card + 16*D/2^J := by linarith
  have realb : (occurrences q M D:ℝ) ≤ (8*T)*a.card + 16*D/T := by
    have cast : (((occurrences q M D:ℚ):ℝ)) ≤ (((((8*2^J:ℕ):ℚ)*a.card + 16*D/2^J):ℚ):ℝ) := by exact_mod_cast qr
    simpa [T] using cast
  have cap : (8*T)*a.card ≤ (ε/2)*D := by
    calc
      _ ≤ (8*T)*(2*(δ*D)) := mul_le_mul_of_nonneg_left ae (by positivity)
      _ = _ := by dsimp [δ];field_simp;ring
  have cap2 : 16*D/T ≤ (ε/2)*D := by
    simpa [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using
      (mul_le_mul_of_nonneg_right small (show (0:ℝ) ≤ D by positivity))
  linarith

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1.H2 := distinct_suffices
end OMA.R_Erdos455_erdos_455_R1_H2_R2
