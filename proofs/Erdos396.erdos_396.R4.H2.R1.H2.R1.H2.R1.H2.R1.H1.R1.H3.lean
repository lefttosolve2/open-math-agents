import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.BoundedPrimeWindows
open Finset Filter
open scoped Classical
-- Digit-block counts adapted from the Erdos396 SeededMovingPrime proof.
/-- Reducing one less than a multiple gives the largest available residue. -/
private theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

private theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

private theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

private theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

private theorem few_carries {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) = (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

private def Failure (p x : ℕ) : Prop :=
  0 < x ∧ p.Prime ∧ x.centralBinom.factorization p < x.factorization p

private theorem fixed_rare (p C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (Failure p)).card ≤ X := by
  by_cases hp : p.Prime
  · let k := 2*C+1
    let q := p^k
    have hq : 2*C ≤ q := (show 2*C ≤ k by dsimp [k]; omega).trans (Nat.lt_pow_self hp.one_lt).le
    obtain ⟨L,low⟩ := few_carries hp k (2*C) (by dsimp [k]; omega)
    refine ⟨L, fun X hX => ?_⟩
    let high := (Icc 1 (X/q)).image (q*·)
    have budget : 2*C*high.card ≤ X := calc
      _ ≤ 2*C*(X/q) := Nat.mul_le_mul_left _ (by simpa [high, Nat.card_Icc] using
            (card_image_le (s := Icc 1 (X/q)) (f := (q*·))))
      _ ≤ q*(X/q) := Nat.mul_le_mul_right _ hq
      _ ≤ X := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self X q
    apply double_bound _ budget (low X hX)
    apply (card_le_card ?_).trans (card_union_le high _)
    intro x hx
    obtain ⟨hr,hpos,_,hfail⟩ := mem_filter.mp hx
    by_cases hv : k ≤ x.factorization p
    · have hd : q ∣ x := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hv
      have hm := Nat.div_mul_cancel hd
      apply mem_union_left _ (mem_image.mpr ⟨x/q,mem_Icc.mpr ⟨?_,?_⟩,?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos hp.pos k)
      · exact Nat.div_le_div_right (mem_range.mp hr).le
      · exact (Nat.mul_comm ..).trans hm
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega⟩)
  · refine ⟨0,fun X _ => ?_⟩
    have he : (range X).filter (Failure p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hp (mem_filter.mp hx).2.2.1
    simp [he]

private theorem bounded_rare (b C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (fun x => ∃ p < b, Failure p x)).card ≤ X := by
  induction b generalizing C with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨L,hL⟩ := ih (2*C)
    obtain ⟨M,hM⟩ := fixed_rare b (2*C)
    refine ⟨max L M, fun X hX => ?_⟩
    apply double_bound _ (hL X ((le_max_left ..).trans hX)) (hM X ((le_max_right ..).trans hX))
    apply (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hr,p,hp,h⟩ := mem_filter.mp hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,hlt,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

private theorem shift_central_aux (p q : ℕ) (hp : p.Prime) :
    (p * q).centralBinom.factorization p = q.centralBinom.factorization p := by
  haveI := Fact.mk hp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hd : ∀ m : ℕ, 0 < m → (Nat.digits p (p * m)).sum = (Nat.digits p m).sum := by
    intro m hm
    have h := Nat.digits_base_pow_mul (b := p) (k := 1) (m := m) hp.one_lt hm
    rw [pow_one] at h
    rw [h]
    simp
  have h1 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := p * q)
    (n := p * (2 * q)) (Nat.mul_le_mul_left p (by omega))
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := q) (n := 2 * q)
    (by omega)
  have e1 : p * (2 * q) - p * q = p * q := by
    rw [← Nat.mul_sub]
    congr 1
    omega
  have e2 : 2 * q - q = q := by omega
  rw [e1, hd q hq, hd (2 * q) (by omega)] at h1
  rw [e2] at h2
  have h3 : (p - 1) * padicValNat p ((p * (2 * q)).choose (p * q))
      = (p - 1) * padicValNat p ((2 * q).choose q) := by rw [h1, h2]
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) h3
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose, show 2 * (p * q) = p * (2 * q) by ring]
  exact h4

end OMA.BoundedPrimeWindows

open OMA.BoundedPrimeWindows Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro B W C
  obtain ⟨M, bound⟩ := bounded_rare (B+1) (2*(C*W))
  refine ⟨max M W, fun N hN => ?_⟩
  let E := (range (N+W)).filter fun x => ∃ p < B+1, Failure p x
  let row (i : ℕ) := (range N).filter fun a => a+i+1 ∈ E
  refine ⟨(range W).biUnion row, ?_, ?_⟩
  · have each (i : ℕ) : (row i).card ≤ E.card := by
      apply card_le_card_of_injOn (fun a => a+i+1)
      · intro a ha; exact (mem_filter.mp ha).2
      · intro a _ b _ he; dsimp only at he; omega
    have h := (card_biUnion_le (s := range W) (t := row)).trans (sum_le_sum fun i _ => each i)
    simp only [sum_const, card_range, nsmul_eq_mul] at h
    have hc : 2*(C*W)*E.card ≤ N+W := bound _ (by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc] at hc
    change ((range W).biUnion row).card ≤ W * E.card at h
    exact (Nat.mul_le_mul_left C h).trans (by omega)
  · intro a ha p q hp hB hm
    let x := p ^ (q.centralBinom.factorization p + 1) * q
    obtain ⟨lo, hi⟩ : a < x ∧ x ≤ a+W := hm
    have hx : x ∈ E := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), p, by omega, by omega, hp, ?_⟩
      apply (OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.obstruction_iff
        shift_central_aux (by omega : x ≠ 0) hp).2
      exact ⟨q, rfl⟩
    refine mem_biUnion.mpr ⟨x-a-1, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr ha, ?_⟩⟩
    rwa [show a+(x-a-1)+1=x by omega]
