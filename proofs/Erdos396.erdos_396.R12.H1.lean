import OMAReductions.R_Erdos396_erdos_396_R12
import Mathlib

open Finset
open scoped Classical

namespace OMAR12H1Aux

theorem digit_mod (p c m r : ℕ) (hp : 0 < p) (hr : r < m) :
    (c % p ^ m) / p ^ r % p = c / p ^ r % p := by
  have h : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

theorem digit_count (p : ℕ) (hp : 1 < p) (W : Finset ℕ) (a : ℕ)
    (ha : ((range p).filter (fun d => 2 * d < p)).card ≤ a) (ap : a ≤ p) :
    ∀ m, ((range (p ^ m)).filter (fun c => ∀ r < m, r ∈ W → 2 * (c / p ^ r % p) < p)).card ≤
      ∏ r ∈ range m, (if r ∈ W then a else p) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [prod_range_succ]
    set G := (range p).filter (fun d => m ∈ W → 2 * d < p) with hGdef
    have hG : G.card ≤ (if m ∈ W then a else p) := by
      split_ifs with hm
      · refine le_trans (card_le_card ?_) ha
        intro d hd
        simp only [hGdef, mem_filter] at hd
        exact mem_filter.mpr ⟨hd.1, hd.2 hm⟩
      · exact (card_filter_le _ _).trans (by simp)
    calc _ ≤ ((((range (p ^ m)).filter (fun c => ∀ r < m, r ∈ W → 2 * (c / p ^ r % p) < p)) ×ˢ G).image
          (fun x => x.1 + p ^ m * x.2)).card := by
          apply card_le_card
          intro c hc
          rw [mem_filter, mem_range] at hc
          rw [mem_image]
          have hpm : 0 < p ^ m := pow_pos (by omega) m
          have htop : c / p ^ m < p := by
            rw [Nat.div_lt_iff_lt_mul hpm, mul_comm, ← pow_succ]; exact hc.1
          refine ⟨(c % p ^ m, c / p ^ m), ?_, Nat.mod_add_div c (p ^ m)⟩
          rw [mem_product, mem_filter, mem_range, hGdef, mem_filter, mem_range]
          refine ⟨⟨Nat.mod_lt _ hpm, fun r hr hrW => ?_⟩, htop, fun hmW => ?_⟩
          · rw [digit_mod p c m r (by omega) hr]; exact hc.2 r (by omega) hrW
          · have := hc.2 m (by omega) hmW
            rwa [Nat.mod_eq_of_lt htop] at this
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ _ := Nat.mul_le_mul ih hG

theorem small_card (p : ℕ) (hp : 1 < p) :
    ((range p).filter (fun d => 2 * d < p)).card ≤ (p + 1) / 2 := by
  calc _ ≤ (range ((p + 1) / 2)).card := by
        apply card_le_card
        intro d hd
        rw [mem_filter, mem_range] at hd
        rw [mem_range]; omega
    _ = _ := card_range _

theorem prod_block (p a s m' E : ℕ) (h : s + m' ≤ E) :
    ∏ r ∈ range E, (if r ∈ Ico s (s + m') then a else p) = a ^ m' * p ^ (E - m') := by
  rw [prod_ite, prod_const, prod_const]
  have h1 : (range E).filter (fun r => r ∈ Ico s (s + m')) = Ico s (s + m') := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [filter_not, h1, card_sdiff, inter_eq_left.mpr (by intro r; simp only [mem_Ico, mem_range]; omega)]
  simp only [Nat.card_Ico, card_range]
  congr 2 <;> omega

theorem desc_le (p n w m : ℕ) (hp : p.Prime) (hw : w ≤ n) (h : ∀ i < w, ¬ p ^ m ∣ n - i) :
    (n.descFactorial w).factorization p ≤ w * m := by
  have : ∀ k ≤ w, (n.descFactorial k).factorization p ≤ k * m := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega)
        (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]
      have h1 := ih (by omega)
      have h2 : (n - k).factorization p < m := by
        by_contra hc
        exact h k (by omega) ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
      simp only [Finsupp.add_apply]
      rw [add_mul, one_mul]; omega
  exact this w le_rfl

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

theorem carries_ge (p n D : ℕ) (hp : p.Prime) :
    ((range D).filter (fun r => p ≤ 2 * (n / p ^ r % p))).card ≤ (Nat.centralBinom n).factorization p := by
  rw [kumB p n (max D (Nat.log p (2 * n)) + 1) hp (by omega)]
  refine card_le_card_of_injOn (fun r => r + 1) ?_ ?_
  · intro r hr
    rw [mem_coe, mem_filter, mem_range] at hr
    rw [mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨Nat.le_add_left 1 r, Nat.succ_lt_succ (lt_of_lt_of_le hr.1 (le_max_left _ _))⟩, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    calc p ^ r * p = p * p ^ r := by ring
      _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr.2
      _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
      _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  · intro a _ b _ h
    simpa using h

theorem exists_m' (p a X : ℕ) (hp : 0 < p) (ha : a < p) : ∃ m : ℕ, X * a ^ m ≤ p ^ m := by
  have hX : (0:ℝ) < 1 / ((X:ℝ) + 1) := by positivity
  have hy : (a:ℝ) / p < 1 := by
    rw [div_lt_one (by exact_mod_cast hp)]; exact_mod_cast ha
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hX hy
  refine ⟨m, ?_⟩
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hm
  have : ((a ^ m * (X + 1) : ℕ) : ℝ) < ((1 * p ^ m : ℕ) : ℝ) := by push_cast; exact hm
  have := Nat.cast_lt.mp this
  nlinarith [Nat.zero_le (a ^ m)]


noncomputable def bigc (p c m' n : ℕ) : ℕ := ((range (c * m')).filter (fun r => p ≤ 2 * (n / p ^ r % p))).card

noncomputable def Aset (w p m N : ℕ) : Finset ℕ := (range N).filter (fun n => w ≤ n ∧ ∃ i < w, p ^ m ∣ n - i)

noncomputable def Bset (p c m' N : ℕ) : Finset ℕ := (range N).filter (fun n => bigc p c m' n < c)

noncomputable def Bj (p E m' j : ℕ) : Finset ℕ :=
  (range (p ^ E)).filter (fun n => ∀ r < E, r ∈ Ico (j * m') (j * m' + m') → 2 * (n / p ^ r % p) < p)

theorem A_card (w p m N K : ℕ) (hp : 0 < p) (hm : 4 * K * w ≤ p ^ m) (hN : 4 * K * w ≤ N) :
    2 * K * (Aset w p m N).card ≤ N := by
  have hpm : 0 < p ^ m := pow_pos hp m
  have hsub : Aset w p m N ⊆ (range w).biUnion (fun i => (range (N / p ^ m + 1)).image (fun q => i + p ^ m * q)) := by
    intro n hn
    rw [Aset, mem_filter, mem_range] at hn
    obtain ⟨hnN, hwn, i, hi, hd⟩ := hn
    rw [mem_biUnion]
    refine ⟨i, mem_range.mpr hi, mem_image.mpr ⟨(n - i) / p ^ m, mem_range.mpr ?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · have := Nat.mul_div_cancel' hd
      omega
  have hc : (Aset w p m N).card ≤ w * (N / p ^ m + 1) := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ i ∈ range w, ((range (N / p ^ m + 1)).image (fun q => i + p ^ m * q)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range w, (N / p ^ m + 1) := sum_le_sum (fun i _ => card_image_le.trans (by simp))
      _ = _ := by simp
  have h1 : 4 * K * w * (N / p ^ m) ≤ N :=
    (Nat.mul_le_mul_right _ hm).trans (by rw [mul_comm]; exact Nat.div_mul_le_self N (p ^ m))
  calc 2 * K * (Aset w p m N).card ≤ 2 * K * (w * (N / p ^ m + 1)) := Nat.mul_le_mul_left _ hc
    _ ≤ N := by nlinarith

theorem Bj_card (p E m' j : ℕ) (hp : 1 < p) (h : j * m' + m' ≤ E) :
    (Bj p E m' j).card ≤ ((p + 1) / 2) ^ m' * p ^ (E - m') :=
  (digit_count p hp (Ico (j * m') (j * m' + m')) ((p + 1) / 2) (small_card p hp) (by omega) E).trans
    (prod_block p ((p + 1) / 2) (j * m') m' E h).le

theorem B_sub (p c m' N E : ℕ) (hNE : N ≤ p ^ E) (hcE : c * m' ≤ E) :
    Bset p c m' N ⊆ (range c).biUnion (Bj p E m') := by
  intro n hn
  rw [Bset, mem_filter, mem_range] at hn
  obtain ⟨hnN, hbc⟩ := hn
  by_contra hcon
  rw [mem_biUnion] at hcon
  push_neg at hcon
  have hex : ∀ j, ∃ r, j < c → (r ∈ Ico (j * m') (j * m' + m') ∧ p ≤ 2 * (n / p ^ r % p)) := by
    intro j
    by_cases hj : j < c
    · by_contra hno
      push_neg at hno
      apply hcon j (mem_range.mpr hj)
      rw [Bj, mem_filter, mem_range]
      exact ⟨by omega, fun r _ hrI => (hno r).2 hrI⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using hex
  have hcb : c ≤ bigc p c m' n := by
    calc c = (range c).card := (card_range c).symm
      _ ≤ bigc p c m' n := by
        unfold bigc
        refine card_le_card_of_injOn f (fun j hj => ?_) (fun i hi j hj hij => ?_)
        · rw [mem_coe, mem_range] at hj
          obtain ⟨hI, hbig⟩ := hf j hj
          rw [mem_Ico] at hI
          rw [mem_coe, mem_filter, mem_range]
          refine ⟨lt_of_lt_of_le hI.2 ?_, hbig⟩
          rw [show j * m' + m' = (j + 1) * m' by ring]
          exact Nat.mul_le_mul_right m' hj
        · rw [mem_coe, mem_range] at hi hj
          obtain ⟨hIi, _⟩ := hf i hi
          obtain ⟨hIj, _⟩ := hf j hj
          rw [mem_Ico] at hIi hIj
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have := Nat.mul_le_mul_right m' (show i + 1 ≤ j by omega)
            rw [add_mul, one_mul] at this
            omega
          · have := Nat.mul_le_mul_right m' (show j + 1 ≤ i by omega)
            rw [add_mul, one_mul] at this
            omega
  omega

theorem B_card (p c m' N K : ℕ) (hp : 1 < p) (hm' : 2 * K * c * p * ((p + 1) / 2) ^ m' ≤ p ^ m')
    (hN2 : p ^ (c * m') ≤ N) : 2 * K * (Bset p c m' N).card ≤ N := by
  have hN0 : N ≠ 0 := by have := pow_pos (by omega : 0 < p) (c * m'); omega
  have hlog : c * m' ≤ Nat.log p N := Nat.le_log_of_pow_le hp hN2
  have hNE : N ≤ p ^ (Nat.log p N + 1) := (Nat.lt_pow_succ_log_self hp N).le
  have hcard : (Bset p c m' N).card ≤ c * (((p + 1) / 2) ^ m' * p ^ (Nat.log p N + 1 - m')) := by
    calc _ ≤ _ := card_le_card (B_sub p c m' N _ hNE (by omega))
      _ ≤ ∑ j ∈ range c, (Bj p (Nat.log p N + 1) m' j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ range c, ((p + 1) / 2) ^ m' * p ^ (Nat.log p N + 1 - m') :=
          sum_le_sum (fun j hj => Bj_card p _ m' j hp (by
            have := Nat.mul_le_mul_right m' (show j + 1 ≤ c from mem_range.mp hj)
            rw [add_mul, one_mul] at this
            omega))
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · subst hc0
    rw [zero_mul, Nat.le_zero] at hcard
    rw [hcard]; simp
  · have hm'E : m' ≤ Nat.log p N := le_trans (Nat.le_mul_of_pos_left m' hc0) hlog
    have h1 : p * (2 * K * (c * (((p + 1) / 2) ^ m' * p ^ (Nat.log p N + 1 - m')))) ≤
        p ^ m' * p ^ (Nat.log p N + 1 - m') := by
      calc p * (2 * K * (c * (((p + 1) / 2) ^ m' * p ^ (Nat.log p N + 1 - m')))) =
          (2 * K * c * p * ((p + 1) / 2) ^ m') * p ^ (Nat.log p N + 1 - m') := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hm'
    have h2 : p ^ m' * p ^ (Nat.log p N + 1 - m') = p ^ (Nat.log p N) * p := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have h3 : p ^ (Nat.log p N) * p ≤ p * N := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hN0)
    have hX : 2 * K * (c * (((p + 1) / 2) ^ m' * p ^ (Nat.log p N + 1 - m'))) ≤ N :=
      Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < p)
    exact (Nat.mul_le_mul_left _ hcard).trans hX

theorem sub (w p m m' N : ℕ) (hp : p.Prime) :
    (range N).filter (fun n => w ≤ n ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p)
      ⊆ Aset w p m N ∪ Bset p (w * m) m' N := by
  intro n hn
  rw [mem_filter, mem_range] at hn
  obtain ⟨hnN, hwn, hlt⟩ := hn
  rw [mem_union]
  by_contra hc
  push_neg at hc
  obtain ⟨hnA, hnB⟩ := hc
  have h1 := desc_le p n w m hp hwn (fun i hi hd => hnA (by
    rw [Aset, mem_filter, mem_range]; exact ⟨hnN, hwn, i, hi, hd⟩))
  have h2 : w * m ≤ bigc p (w * m) m' n := by
    by_contra h
    exact hnB (by rw [Bset, mem_filter, mem_range]; exact ⟨hnN, by omega⟩)
  have h3 := carries_ge p n ((w * m) * m') hp
  unfold bigc at h2
  omega

end OMAR12H1Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R12.H1 := by
  intro w p K hp hK
  have hp1 := hp.one_lt
  obtain ⟨m, hm⟩ := OMAR12H1Aux.exists_m' p 1 (4 * K * w) (by omega) hp1
  rw [one_pow, mul_one] at hm
  obtain ⟨m', hm'⟩ := OMAR12H1Aux.exists_m' p ((p + 1) / 2) (2 * K * (w * m) * p) (by omega) (by omega)
  refine ⟨max (4 * K * w) (p ^ ((w * m) * m')), fun N hN => ?_⟩
  have hN1 : 4 * K * w ≤ N := le_of_max_le_left hN
  have hN2 : p ^ ((w * m) * m') ≤ N := le_of_max_le_right hN
  show K * ((range N).filter (fun n => w ≤ n ∧
    n.centralBinom.factorization p < (n.descFactorial w).factorization p)).card ≤ N
  have hA := OMAR12H1Aux.A_card w p m N K (by omega) hm hN1
  have hB := OMAR12H1Aux.B_card p (w * m) m' N K hp1 hm' hN2
  have hs := card_le_card (OMAR12H1Aux.sub w p m m' N hp)
  have hu := card_union_le (OMAR12H1Aux.Aset w p m N) (OMAR12H1Aux.Bset p (w * m) m' N)
  have hk := Nat.mul_le_mul_left K (hs.trans hu)
  rw [mul_add] at hk
  rw [mul_assoc] at hA hB
  omega
