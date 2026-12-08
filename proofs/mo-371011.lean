import OMAStatements.S_mo_371011

open Finset Real OMA.S_mo_371011
namespace Kubi
abbrev Resid := (p : ℕ) → ZMod p
def cell {α} (U : Finset α) (v : α → Resid) (t : Finset ℕ) (r : Resid) := U.filter fun z => ∀ p ∈ t, v z p = r p
def obs {κ : ℕ} (a : Fin κ → ℤ) (s : Finset ℕ) (z : Resid) : ℕ → Fin κ → Bool := fun p => if p ∈ s then labels a (z p) else fun _ => false
noncomputable def B (n : ℕ) : ℝ := 1 + log ((n:ℝ)+1) + ∑ p ∈ n.primesLE, log p / p
noncomputable def vol (X : ℝ) (t : Finset ℕ) := X / ∏ p ∈ t, (p:ℝ)
noncomputable def A (k : ℕ) := 3 * exp (10 * exp 1 * k)

lemma weight (N : ℕ) (hN : 0 < N) : ∑ p ∈ N.primesLE, log (p : ℝ) / p ≤ 2 * log N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have H (p : ℕ) (hp : p ∈ N.primesLE) : (N : ℝ)*(log p / p) ≤ 2*((N.factorial.factorization p : ℕ):ℝ)*log p := by
    obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hp
    have hq : 1 ≤ N/p := (Nat.one_le_div_iff hp.pos).mpr hpN
    have hd := Nat.div_add_mod N p
    have hr := Nat.mod_lt N hp.pos
    have hh : N ≤ 2*(N/p)*p := by nlinarith [Nat.mul_le_mul_right p hq]
    have hf : N/p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
    have hhh : (N:ℝ) ≤ 2*(N.factorial.factorization p : ℕ)*p := by exact_mod_cast hh.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hf))
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hh2 := mul_le_mul_of_nonneg_right hhh (log_nonneg (x := (p:ℝ)) (by exact_mod_cast hp.one_le))
    field_simp; linarith
  have hs : ∑ p ∈ N.primesLE, ((N.factorial.factorization p : ℕ):ℝ)*log p ≤ log N.factorial := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
      exact Finsupp.mem_support_iff.mpr (Nat.one_le_iff_ne_zero.mp ((hp.dvd_iff_one_le_factorization N.factorial_ne_zero).mp (Nat.dvd_factorial hp.pos hle)))
    · intro i hi h; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg i)
  have hF := Nat.factorial_le_pow N
  have hF' := Real.log_le_log (show (0:ℝ) < N.factorial by positivity) (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast hF)
  rw [log_pow] at hF'
  have := sum_le_sum H
  rw [← mul_sum] at this
  simp_rw [mul_assoc (2:ℝ)] at this
  rw [← mul_sum] at this
  nlinarith
lemma bge (n : ℕ) : 1 ≤ B n := by
  have := Real.log_nonneg (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold B; have : 0 ≤ ∑ p ∈ n.primesLE, log (p:ℝ) / p := sum_nonneg fun i hi => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  linarith
lemma bgrow (n : ℕ) : B n + (if (n+1).Prime then log (n+1:ℕ) / (n+1:ℕ) else 0) ≤ B (n+1) := by
  have h := Real.log_le_log (x := (n:ℝ)+1) (by positivity) (by norm_cast; omega : (n:ℝ)+1 ≤ (n+1:ℕ)+1)
  unfold B; rw [Nat.primesLE_succ]; split_ifs <;> simp [Nat.notMem_primesLE] <;> push_cast at * <;> linarith
lemma btop (n : ℕ) (hn : 1 ≤ n) : B n ≤ 5 * log ((n:ℝ)+1) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : log (2:ℝ) ≤ log ((n:ℝ)+1) := Real.log_le_log (by norm_num) (by linarith)
  have h3 : log (n:ℝ) ≤ log ((n:ℝ)+1) := Real.log_le_log (by linarith) (by linarith)
  unfold B; linarith [weight n hn, Real.log_two_gt_d9]
lemma barrier {L p B b k : ℝ} (hp : 1 < p) (hb : 0 < b) (hl : log p ≤ b) (hB : b + log p / p ≤ B) (hc : b ≤ 5 * log p) (hk : 0 ≤ k) (hL : 10 * exp 1 * k * B ≤ L) :
 exp (-L/b) + 2*k/p * exp (-(L-log p)/b) ≤ exp (-L/B) := by
  have hp' := hp.trans' zero_lt_one
  have hl' := log_pos hp
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hrat : exp (log p / b) ≤ exp 1 := exp_le_exp.mpr ((div_le_one hb).mpr hl)
  have aux : 2*k/p * exp 1 ≤ L/b - L/B := by
    rw [show L/b - L/B = L*(B-b)/(B*b) by field_simp]
    apply (le_div_iff₀ (mul_pos hB' hb)).mpr
    have hL' : 0 ≤ L := le_trans (by positivity) hL
    apply le_trans _ (mul_le_mul_of_nonneg_left (show log p/p ≤ B-b by linarith) hL')
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*k*exp 1*B by positivity), mul_le_mul_of_nonneg_right hL hl'.le]
  calc
    _ = exp (-L/b) * (1 + 2*k/p * exp (log p / b)) := by rw [show -(L-log p)/b = -L/b + log p / b by ring, exp_add]; ring
    _ ≤ exp (-L/b) * exp (L/b-L/B) := by
      apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hrat (show 0 ≤ 2*k/p by positivity), add_one_le_exp (L/b-L/B)]
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma step {α : Type*} {κ : ℕ} (a : Fin κ → ℤ) (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) (U : Finset α) (v : α → Resid) (w : α → ℝ) (t : Finset ℕ) (hpt : p ∉ t) (r : Resid) (E H : ℝ) (hH : 0 ≤ H)
 (h0 : ∀ f : (ℕ → Fin κ → Bool) → ℝ, (∀ b, |f b| ≤ 1) → |∑ z ∈ cell U v t r, w z * f (obs a s (v z))| ≤ E)
 (h1 : ∀ u : ZMod p, ∀ f : (ℕ → Fin κ → Bool) → ℝ, (∀ b, |f b| ≤ 1) → |∑ z ∈ cell U v (insert p t) (Function.update r p u), w z * f (obs a s (v z))| ≤ H)
 (f : (ℕ → Fin κ → Bool) → ℝ) (hf : ∀ b, |f b| ≤ 1) :
 |∑ z ∈ cell U v t r, w z * f (obs a (insert p s) (v z))| ≤ E + 2 * κ * H := by
  classical
  let T := univ.image fun i => (a i : ZMod p)
  let g (u : ZMod p) (b : ℕ → Fin κ → Bool) := (f (Function.update b p (labels a u)) - f b) / 2
  have hg u b : |g u b| ≤ 1 := by
    dsimp [g]; rw [abs_div]; norm_num; rw [div_le_one (by norm_num : (0:ℝ)<2)]
    exact (abs_sub _ _).trans (by linarith [hf (Function.update b p (labels a u)), hf b])
  have hc u : cell U v (insert p t) (Function.update r p u) = (cell U v t r).filter (fun z => v z p = u) := by
    ext z; simp only [cell, mem_filter, forall_mem_insert, Function.update_self]
    have eqs : (∀ i ∈ t, v z i = Function.update r p u i) ↔ ∀ i ∈ t, v z i = r i := by
      apply forall₂_congr; intro i hi; rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hpt)]
    tauto
  have he (z : α) : f (obs a (insert p s) (v z)) = f (obs a s (v z)) + ∑ u ∈ T, if v z p = u then 2 * g u (obs a s (v z)) else 0 := by
    have ho : obs a (insert p s) (v z) = Function.update (obs a s (v z)) p (labels a (v z p)) := by
      ext i j; by_cases h : i = p
      · subst i; simp [obs]
      · simp [obs,h,Function.update_of_ne]
    rw [ho]; by_cases h : v z p ∈ T
    · simp [h,g]; ring
    · have hz : labels a (v z p) = (fun _ => false) := by
        funext j; simp only [labels, decide_eq_false_iff_not]; intro heq; apply h; exact mem_image.mpr ⟨j, mem_univ _, heq.symm⟩
      have heq : Function.update (obs a s (v z)) p (labels a (v z p)) = obs a s (v z) := by
        rw [hz, show (fun _ : Fin κ => false) = obs a s (v z) p by simp [obs,hp], Function.update_eq_self]
      simp [heq,h]
  have hh := calc
    |∑ z ∈ cell U v t r, w z * f (obs a (insert p s) (v z))| = |(∑ z ∈ cell U v t r, w z * f (obs a s (v z))) + ∑ u ∈ T, 2 * ∑ z ∈ cell U v (insert p t) (Function.update r p u), w z * g u (obs a s (v z))| := by
      simp only [he, mul_add, Finset.mul_sum, mul_ite, mul_zero, sum_add_distrib, hc, sum_filter]
      congr 2; rw [sum_comm]; apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro z hz; split <;> ring
    _ ≤ E + ∑ u ∈ T, 2*H := by
      apply (abs_add_le ..).trans; apply add_le_add (h0 f hf)
      apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro u hu; rw [abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ))]; gcongr; exact h1 u (g u) (hg u)
  apply hh.trans; simp; have hcard : T.card ≤ κ := (card_image_le).trans_eq (by simp)
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (T.card:ℝ) ≤ κ) hH]

lemma indBound {α : Type*} {κ : ℕ} (hk : 0 < κ) (a : Fin κ → ℤ) (U : Finset α) (v : α → Resid) (w : α → ℝ) (X : ℝ) (P : Finset ℕ)
 (hdis : ∀ t ⊆ P, ∀ r, |∑ z ∈ cell U v t r, w z| ≤ 1)
 (habs : ∀ t ⊆ P, ∀ r, (∑ z ∈ cell U v t r, |w z|) ≤ 2 * vol X t + 1) :
 ∀ n, n.primesLE ⊆ P → ∀ t ⊆ P, Disjoint t n.primesLE → ∀ r, 1 ≤ vol X t →
 ∀ f : (ℕ → Fin κ → Bool) → ℝ, (∀ b, |f b| ≤ 1) → |∑ z ∈ cell U v t r, w z * f (obs a n.primesLE (v z))| ≤ A κ * vol X t * exp (-log (vol X t) / B n) := by
  classical
  have hA : 1 ≤ A κ := by unfold A; linarith [Real.one_le_exp (show 0 ≤ 10 * exp 1 * κ by positivity)]
  intro n; induction n with
  | zero =>
    intro hn t ht hd r hV f hf
    have hE : 1 ≤ vol X t * exp (-log (vol X t) / B 0) := by simp [B, Real.exp_neg, exp_log (lt_of_lt_of_le zero_lt_one hV), ne_of_gt (lt_of_lt_of_le zero_lt_one hV)]
    have he (z : α) : obs a (Nat.primesLE 0) (v z) = fun _ _ => false := by funext i j; simp [obs]
    simp_rw [he]; rw [← sum_mul,abs_mul]
    have := mul_le_mul (hdis t ht r) (hf (fun _ _ => false)) (abs_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ vol X t * exp (-log (vol X t) / B 0))]
  | succ n ih =>
    intro hn t ht hd r hT f hf
    let T := vol X t
    have hT' : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hL := log_nonneg hT
    have hb : 0 < B n := zero_lt_one.trans_le (bge _)
    have hB : 0 < B (n+1) := zero_lt_one.trans_le (bge _)
    have hmono := Nat.primesLE_mono (Nat.le_succ n)
    by_cases hp : (n+1).Prime
    · have hg := bgrow n; rw [if_pos hp] at hg
      let p : ℝ := (n+1:ℕ)
      have hp' : 1 < p := by dsimp [p]; exact_mod_cast hp.one_lt
      have hlp : log p ≤ B n := by
        unfold B; dsimp [p]; push_cast; have : 0 ≤ ∑ q ∈ n.primesLE, log (q:ℝ) / q := sum_nonneg fun q _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _); linarith
      by_cases hlarge : 10 * exp 1 * κ * B (n+1) ≤ log T
      · have hκ : (1:ℝ) ≤ κ := by exact_mod_cast hk
        have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
        have hpT : log p ≤ log T := by
          have h' : 0 ≤ log p / p := div_nonneg (log_pos hp').le (by linarith)
          change B n + log p / p ≤ _ at hg
          nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 10 * exp 1 * κ by nlinarith) hB.le]
        have hpT' : p ≤ T := (Real.log_le_log_iff (by linarith) hT').mp hpT
        have hm : n+1 ∈ (n+1).primesLE := Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩
        have hpt : n+1 ∉ t := fun h => Finset.disjoint_left.mp hd h hm
        have hnew : vol X (insert (n+1) t) = T/p := by simp [vol,T,p,prod_insert hpt,div_div,mul_comm]
        rw [Nat.primesLE_succ, if_pos hp]
        apply (step a _ _ (Nat.notMem_primesLE _) U v w t hpt r _ _ (by positivity : 0 ≤ A κ * (T/p) * exp (-log (T/p)/B n))
          (ih (hmono.trans hn) t ht (hd.mono_right hmono) r hT) (fun u => ?_) f hf).trans
        · have hh := barrier hp' hb hlp hg (by simpa [p] using btop n (by have := hp.one_lt; omega : 1 ≤ n)) (Nat.cast_nonneg κ) hlarge
          rw [log_div hT'.ne' (by linarith : p ≠ 0)]
          convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A κ * T) using 1 <;> dsimp [T] <;> ring
        · have hd' : Disjoint (insert (n+1) t) n.primesLE := by simp [Nat.notMem_primesLE, hd.mono_right hmono]
          simpa [hnew] using ih (hmono.trans hn) (insert (n+1) t) (insert_subset (hn hm) ht) hd' (Function.update r (n+1) u) (by rw [hnew]; exact (one_le_div (by linarith)).mpr hpT')
      · have he : 3 ≤ A κ * exp (-log T / B (n+1)) := by
          unfold A; rw [mul_assoc, ← exp_add]; apply le_mul_of_one_le_right (by norm_num); apply one_le_exp
          rw [neg_div]; linarith [(div_le_iff₀ hB).mpr (le_of_not_ge hlarge)]
        apply (abs_sum_le_sum_abs ..).trans
        apply (sum_le_sum (fun z _ => (abs_mul ..).le.trans (mul_le_of_le_one_right (abs_nonneg _) (hf _)))).trans
        nlinarith [habs t ht r, mul_le_mul_of_nonneg_right he hT'.le]
    · have hh := ih (hmono.trans hn) t ht (hd.mono_right hmono) r hT f hf
      rw [Nat.primesLE_succ, if_neg hp]; apply hh.trans
      have hg := bgrow n; simp [hp] at hg
      apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
      rw [neg_div,neg_div]; exact neg_le_neg (div_le_div_of_nonneg_left hL hb hg)

def natraw (n : ℕ) : Resid := fun _p => (n+1:ℕ)
lemma count_blocks (m d r : ℕ) (hr : r < d) : ((range (m*d)).filter (fun n => n%d = r)).card = m := by
  have eqs : (range (m*d)).filter (fun n => n%d = r) = (range m).image (fun i => r+d*i) := by
    ext n; simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hlt,he⟩; refine ⟨n/d,(Nat.div_lt_iff_lt_mul (by omega)).mpr hlt,?_⟩; rw [← he,Nat.mod_add_div]
    · rintro ⟨i,hi,rfl⟩; constructor
      · nlinarith [Nat.mul_le_mul_left d (show i+1 ≤ m from hi)]
      · simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  rw [eqs,card_image_of_injective,card_range]
  intro i j hij; dsimp at hij; exact Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (Nat.add_left_cancel hij)
lemma count_ap (N d r : ℕ) (hr : r < d) : |(((range N).filter (fun n => n%d = r)).card:ℝ) - (N:ℝ)/d| ≤ 1 := by
  have hd : 0<d := by omega
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have h1 := Nat.div_mul_le_self N d
  have h2 : N < (N/d+1)*d := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hd
  have hmono {i j : ℕ} (h : i ≤ j) := card_le_card (filter_subset_filter (fun n => n%d=r) (range_mono h))
  have hlo := hmono h1
  have hhi := hmono h2.le
  rw [count_blocks _ _ _ hr] at hlo hhi
  rw [abs_le]; constructor
  · have h' : (N:ℝ)/d ≤ (N/d:ℕ)+1 := (div_le_iff₀ hd').mpr (by exact_mod_cast h2.le)
    have hl : ((N/d:ℕ):ℝ) ≤ _ := (Nat.cast_le (α:=ℝ)).mpr hlo
    linarith
  · have h' : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ hd').mpr (by exact_mod_cast h1)
    have hh : (((range N).filter (fun n => n%d=r)).card:ℝ) ≤ (N/d:ℕ)+1 := by exact_mod_cast hhi
    linarith
lemma combine {n z : ℕ} (t : Finset ℕ) (ht : ∀ q ∈ t, Nat.Prime q) (h : ∀ q ∈ t, Nat.ModEq q n z) : Nat.ModEq (∏ q ∈ t, q) n z := by
  induction t using Finset.induction_on with
  | empty => simp [Nat.ModEq] <;> omega
  | @insert p t hp ih =>
    have hP := ht p (mem_insert_self ..)
    have hc : p.Coprime (∏ q ∈ t, q) := by
      apply Nat.Coprime.prod_right; intro q hq; exact (Nat.coprime_primes hP (ht q (mem_insert_of_mem hq))).mpr (ne_of_mem_of_not_mem hq hp).symm
    rw [prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hc]; exact ⟨h p (mem_insert_self ..), ih (fun q hq => ht q (mem_insert_of_mem hq)) (fun q hq => h q (mem_insert_of_mem hq))⟩
lemma count_cell (N : ℕ) (t : Finset ℕ) (ht : ∀ q ∈ t, Nat.Prime q) (r : Resid) : |((cell (range N) natraw t r).card:ℝ) - vol N t| ≤ 1 := by
  let d := ∏ p ∈ t, p
  let b (q : ℕ) := (r q - 1).val
  have h0 q (hq : q ∈ t) : id q ≠ 0 := (ht q hq).ne_zero
  have hc : (t:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij; exact (Nat.coprime_primes (ht i hi) (ht j hj)).mpr hij
  let R := Nat.chineseRemainderOfFinset b id t h0 hc
  have hR : R.val < d := Nat.chineseRemainderOfFinset_lt_prod b id h0 hc
  have he n : (∀ q ∈ t, natraw n q = r q) ↔ n % d = R.val := by
    have hh q (hq : q ∈ t) : natraw n q = r q ↔ Nat.ModEq q n (b q) := by
      haveI : NeZero q := ⟨h0 q hq⟩
      rw [← ZMod.natCast_eq_natCast_iff, show ((b q:ℕ):ZMod q) = r q - 1 by simp [b]]
      simp [natraw,eq_sub_iff_add_eq]
    rw [← Nat.mod_eq_of_lt hR]; change _ ↔ n ≡ R.val [MOD d]
    constructor
    · intro h; apply combine t ht; intro q hq; exact ((hh q hq).mp (h q hq)).trans (R.property q hq).symm
    · intro h q hq; apply (hh q hq).mpr; exact (h.of_dvd (dvd_prod_of_mem id hq)).trans (R.property q hq)
  have eqs : cell (range N) natraw t r = (range N).filter (fun n => n%d = R.val) := by ext n; simp [cell,he]
  rw [eqs]; simpa [vol,d] using (count_ap N d R.val hR)

abbrev Raw (y : ℝ) := (p : PrimeIndex y) → Fin p.val
noncomputable def modelraw {y : ℝ} (z : Raw y) : Resid := fun p => if h : p ∈ (Nat.floor y).primesLE then ((z ⟨p,h⟩).val : ZMod p) else 0
lemma posP {y : ℝ} (p : PrimeIndex y) : 0 < p.val := (Nat.mem_primesLE.mp p.property).2.pos
lemma model_cell (y : ℝ) (t : Finset ℕ) (ht : t ⊆ (Nat.floor y).primesLE) (r : Resid) : ((cell univ (modelraw (y:=y)) t r).card:ℝ) / Fintype.card (Raw y) = vol 1 t := by
  classical
  let el (p : PrimeIndex y) : Fin p.val := ⟨(r p.val).val, @ZMod.val_lt _ ⟨(posP p).ne'⟩ _⟩
  let S (p : PrimeIndex y) : Finset (Fin p.val) := if p.val ∈ t then {el p} else univ
  have heq : cell univ (modelraw (y:=y)) t r = Fintype.piFinset S := by
    ext z; simp only [cell,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h p; by_cases hp : p.val ∈ t
      · simp only [S, if_pos hp, mem_singleton]; apply Fin.ext
        have := h p.val hp; simp only [modelraw,dif_pos p.property] at this
        simpa [el,ZMod.val_natCast_of_lt (z p).isLt] using congrArg ZMod.val this
      · simp [S,hp]
    · intro h p hp; let j : PrimeIndex y := ⟨p,ht hp⟩; have hj : z j = el j := by simpa [S,j,hp] using h j
      haveI : NeZero p := ⟨(posP j).ne'⟩
      simp only [modelraw, dif_pos (ht hp)]; change ((z j).val : ZMod p) = r p; rw [hj]; simp [el,j]
  rw [heq, Fintype.card_piFinset,Fintype.card_pi]; simp only [Fintype.card_fin,Nat.cast_prod,← prod_div_distrib]
  have hh (p : PrimeIndex y) : ((S p).card:ℝ) / p.val = if p.val ∈ t then (1:ℝ) / p.val else 1 := by
    by_cases hp : p.val ∈ t <;> simp [S,hp,(show (p.val:ℝ) ≠ 0 by exact_mod_cast (posP p).ne')]
  simp_rw [hh]; rw [prod_coe_sort (f := fun p : ℕ => if p ∈ t then (1:ℝ)/p else 1)]; simp [vol, inter_eq_right.mpr ht]
lemma model_mass {κ : ℕ} (y : ℝ) (a : Fin κ → ℤ) (b : Pattern κ y) : (((univ : Finset (Raw y)).filter (fun z => (fun p : PrimeIndex y => labels a (modelraw z p.val)) = b)).card : ℝ) / Fintype.card (Raw y) = modelMass y a b := by
  classical
  let S (p : PrimeIndex y) := (univ : Finset (Fin p.val)).filter (fun r => labels a (r.val : ZMod p.val) = b p)
  have heq : (univ.filter (fun z : Raw y => (fun p : PrimeIndex y => labels a (modelraw z p.val)) = b)) = Fintype.piFinset S := by ext z; simp [funext_iff,S,modelraw]
  rw [heq,Fintype.card_piFinset,Fintype.card_pi]; simp [prod_div_distrib,modelMass,S]
lemma emp_mass {κ : ℕ} (x y : ℝ) (a : Fin κ → ℤ) (b : Pattern κ y) : (((range (Nat.floor x)).filter (fun n => (fun p : PrimeIndex y => labels a ((n+1:ℕ) : ZMod p.val)) = b)).card : ℝ) / Nat.floor x = empiricalMass x y a b := by
  classical
  unfold empiricalMass; congr 2; apply card_bij (fun n _ => n+1)
  · intro n hn; simp only [mem_filter,mem_range] at hn; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hn.2⟩
  · intro n hn m hm; omega
  · intro n hn; obtain ⟨h,hb⟩ := mem_filter.mp hn; obtain ⟨h1,h2⟩ := mem_Icc.mp h
    refine ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩; simpa [show n-1+1=n by omega] using hb
lemma fiber_sum {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (F : α → β) (g : β → ℝ) : ∑ b, (((s.filter fun z => F z = b).card:ℝ) * g b) = ∑ z ∈ s, g (F z) := by
  simp_rw [← nsmul_eq_mul, ← sum_const, sum_filter]; rw [sum_comm]; simp
lemma discrete {κ : ℕ} (hk : 0 < κ) (a : Fin κ → ℤ) (x y : ℝ) (hx : 1 ≤ x) : totalVariation x y a ≤ A κ * exp (-log (Nat.floor x) / B (Nat.floor y)) := by
  classical
  let N := Nat.floor x
  let P := (Nat.floor y).primesLE
  let M := Fintype.card (Raw y)
  let U := (range N).disjSum (univ : Finset (Raw y))
  let v : ℕ ⊕ Raw y → Resid := Sum.elim natraw modelraw
  let w : ℕ ⊕ Raw y → ℝ := Sum.elim (fun _ => 1) (fun _ => -(N:ℝ)/M)
  have hNn : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hNn
  have hN' : (0:ℝ) < N := by linarith
  have ecell (t : Finset ℕ) (r : Resid) : cell U v t r = (cell (range N) natraw t r).disjSum (cell univ modelraw t r) := by ext z; cases z <;> simp [cell,U,v]
  have mass_eq (t : Finset ℕ) (ht : t ⊆ P) (r : Resid) : ((cell univ (modelraw (y:=y)) t r).card:ℝ) * ((N:ℝ)/M) = vol N t := by
    have hh := model_cell y t ht r; change _ / (M:ℝ) = _ at hh; rw [show ((cell univ (modelraw (y:=y)) t r).card:ℝ) * ((N:ℝ)/M) = N * (((cell univ (modelraw (y:=y)) t r).card:ℝ)/M) by ring, hh]; unfold vol; ring
  have hD (t) (ht : t ⊆ P) (r) := count_cell N t (fun q hq => (Nat.mem_primesLE.mp (ht hq)).2) r
  have hdis (t) (ht : t ⊆ P) (r) : |∑ z ∈ cell U v t r, w z| ≤ 1 := by
    rw [ecell,sum_disjSum]; simpa [w,neg_div, ← sub_eq_add_neg,mass_eq t ht r] using hD t ht r
  have habs (t) (ht : t ⊆ P) (r) : (∑ z ∈ cell U v t r, |w z|) ≤ 2 * vol N t + 1 := by
    rw [ecell,sum_disjSum]; simp [w,abs_div,mass_eq t ht r]; linarith [(abs_le.mp (hD t ht r)).2]
  let d (b : Pattern κ y) := empiricalMass x y a b - modelMass y a b
  let g (b : Pattern κ y) : ℝ := if 0 ≤ d b then 1 else -1
  let F (b : ℕ → Fin κ → Bool) := g (fun p : PrimeIndex y => b p.val)
  have hg b : |g b| ≤ 1 := by dsimp [g]; split <;> norm_num
  have hh := indBound hk a U v w N P hdis habs (Nat.floor y) Subset.rfl ∅ (empty_subset _) (by simp) 0 (by simpa [vol] using hN) F (fun b => hg _)
  simp only [cell,notMem_empty,IsEmpty.forall_iff,implies_true,filter_true_of_mem,vol,prod_empty,div_one] at hh
  let L (n : ℕ) : Pattern κ y := fun p => labels a ((n+1:ℕ):ZMod p.val)
  let R (z : Raw y) : Pattern κ y := fun p => labels a (modelraw z p.val)
  have hsum : (∑ z ∈ U, w z * F (obs a P (v z))) = (N:ℝ) * ∑ b, d b * g b := by
    rw [show U = (range N).disjSum univ by rfl,sum_disjSum]
    have eL n : F (obs a P (v (.inl n))) = g (L n) := by simp [F,obs,v,natraw,L,P]
    have eR z : F (obs a P (v (.inr z))) = g (R z) := by simp [F,obs,v,R,P]
    simp only [eL,eR,w,Sum.elim_inl,Sum.elim_inr,one_mul,← mul_sum]
    rw [← fiber_sum _ L, ← fiber_sum univ R, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro b hb
    dsimp [d]; rw [← model_mass,← emp_mass]; change _ + _ = (N:ℝ) * ((_ / (N:ℝ) - _ / (M:ℝ))*g b); dsimp [L,R,N]; field_simp [N,hN'.ne'] <;> ring
  change |∑ z ∈ U, w z * F (obs a P (v z))| ≤ _ at hh
  rw [hsum,abs_mul,abs_of_pos hN'] at hh
  have hdg b : d b * g b = |d b| := by dsimp [g]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h,lt_of_not_ge]
  simp_rw [hdg] at hh
  have hs : 0 ≤ ∑ b, |d b| := sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hs] at hh
  unfold totalVariation; change (∑ b, |d b|)/2 ≤ _
  nlinarith
end Kubi
open Kubi

theorem OMA.solution : type_of% @OMA.S_mo_371011.main := by
  right; right; intro k hk; refine ⟨A k * exp 1, 1/10, by unfold A; positivity, by norm_num, ?_⟩
  intro a x y hx hy; dsimp only
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans hy
  have hN : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
  have hN' : (1:ℝ) ≤ Nat.floor x := by exact_mod_cast hN
  have hY : 1 ≤ Nat.floor y := Nat.le_floor (by simpa using hy.le)
  have H := bge (Nat.floor y)
  have Hb : 0 < B (Nat.floor y) := zero_lt_one.trans_le H
  have hlog : log x ≤ 1 + log (Nat.floor x) := by
    have := Nat.lt_floor_add_one x
    have hh := Real.log_le_log hx' (show x ≤ 2 * (Nat.floor x:ℝ) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hh; linarith [Real.log_two_lt_d9]
  have hl : -log (Nat.floor x) / B (Nat.floor y) ≤ 1 + -log x / B (Nat.floor y) := by field_simp; linarith
  apply (discrete hk a x y hx).trans
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl) (by unfold A; positivity)).trans
  rw [exp_add, ← mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
  have htop := btop (Nat.floor y) hY
  have hl2 : log ((Nat.floor y:ℝ)+1) ≤ log 2 + log y := by
    rw [← log_mul (by norm_num) hy'.ne']; apply Real.log_le_log (by positivity); linarith [Nat.floor_le hy'.le]
  have hxlog := log_nonneg hx
  by_cases hh : 2 ≤ y
  · have hB : B (Nat.floor y) ≤ 10 * log y := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hh]
    apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg hx'.le _); apply exp_le_exp.mpr
    rw [neg_div,neg_mul,neg_le_neg_iff, ← (show log x / (10 * log y) = (1/10)*(log x / log y) by ring)]
    exact div_le_div_of_nonneg_left hxlog Hb hB
  · have hB : B (Nat.floor y) ≤ 10 := by linarith [Real.log_le_log hy' (le_of_not_ge hh), Real.log_two_lt_d9]
    apply le_add_of_nonneg_of_le (exp_nonneg _) _; change _ ≤ x ^ (-(1/10):ℝ); rw [Real.rpow_def_of_pos hx']; apply exp_le_exp.mpr
    rw [neg_div,mul_neg,neg_le_neg_iff, ← div_eq_mul_one_div]; exact div_le_div_of_nonneg_left hxlog Hb hB
