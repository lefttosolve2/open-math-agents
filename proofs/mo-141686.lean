import OMAStatements.S_mo_141686
namespace OMA.S_mo_141686
open Finset

lemma next_val {k : ℕ} (i : Fin (2*k)) : (next i).val = (i.val + 1) % (2*k) := by
  obtain ⟨k', hk'⟩ : ∃ k', 2*k = k'+1 := ⟨2*k-1, by have := i.2; omega⟩
  unfold next
  revert i
  rw [hk']
  intro i
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : i.val < k' := by
      have := i.2
      have : i.val ≠ k' := fun e => h (Fin.ext e)
      omega
    rw [Nat.mod_eq_of_lt (by omega)]

def Pf (L a : ℕ) : ℕ := ∑ u ∈ range a, min (u+1) (L-u)

lemma Pf_incr (L a c : ℕ) (hac : a < c) (hc : c ≤ L) : Pf L a + min c (L - a) ≤ Pf L c := by
  induction c, hac using Nat.le_induction with
  | base => simp [Pf, sum_range_succ]
  | succ c hc' ih =>
    have := ih (by omega)
    simp only [Pf, sum_range_succ] at this ⊢
    have h1 : 1 ≤ min (c+1) (L-c) := by omega
    omega

lemma Pf_step (L : ℕ) : Pf (L+2) (L+2) = Pf L L + L + 2 := by
  unfold Pf
  rw [sum_range_succ, sum_range_succ']
  have : ∑ k ∈ range L, min (k + 1 + 1) (L + 2 - (k + 1)) =
      ∑ u ∈ range L, (min (u+1) (L-u) + 1) := by
    apply sum_congr rfl
    intro u hu
    simp at hu
    omega
  rw [this, sum_add_distrib]
  simp

lemma Pf_total (L : ℕ) : 4 * Pf L L ≤ (L+1)^2 := by
  induction L using Nat.twoStepInduction with
  | zero => simp [Pf]
  | one => simp [Pf]
  | more L ih _ =>
    rw [Pf_step]
    nlinarith

lemma seg_lemma (D l : ℕ → ℕ) (N n : ℕ) (hD0 : D 0 = 0) (hDN : D N = 0) (hlN : l N = 0)
    (hf : ∀ t < N, D (t+1) ≤ D t + l t) (hb : ∀ t < N, D t ≤ D (t+1) + l (t+1))
    (hz : ∀ t < N, l t = 0 → D t = 0 ∨ n ≤ D t) (hL : ∑ t ∈ range N, l t < 2*n) :
    4 * ∑ t ∈ range N, D t ≤ (∑ t ∈ range N, l t + 1)^2 := by
  set L := ∑ t ∈ range N, l t with hLdef
  have fwd0 : ∀ t, t ≤ N → D t ≤ ∑ s ∈ range t, l s := by
    intro t
    induction t with
    | zero => intro _; simp [hD0]
    | succ t ih =>
      intro ht
      have := ih (by omega)
      have := hf t (by omega)
      rw [sum_range_succ]; omega
  have fwd : ∀ t, t < N → D t ≤ ∑ s ∈ range (t+1), l s := by
    intro t ht
    have := fwd0 t ht.le
    rw [sum_range_succ]; omega
  have bwd0 : ∀ k t, t + k = N → D t ≤ ∑ s ∈ Ico (t+1) (N+1), l s := by
    intro k
    induction k with
    | zero => intro t ht; simp at ht; subst ht; simp [hDN]
    | succ k ih =>
      intro t ht
      have h1 := ih (t+1) (by omega)
      have h2 := hb t (by omega)
      have e : ∑ s ∈ Ico (t+1) (N+1), l s = l (t+1) + ∑ s ∈ Ico (t+1+1) (N+1), l s :=
        sum_eq_sum_Ico_succ_bot (by omega) _
      omega
  have bwd : ∀ k t, t + k = N → t < N → D t ≤ ∑ s ∈ Ico t N, l s := by
    intro k t ht htN
    have h := bwd0 k t ht
    have e1 : ∑ s ∈ Ico (t+1) (N+1), l s = ∑ s ∈ Ico (t+1) N, l s := by
      rw [sum_Ico_succ_top (by omega), hlN, add_zero]
    have e2 : ∑ s ∈ Ico (t+1) N, l s ≤ ∑ s ∈ Ico t N, l s :=
      sum_le_sum_of_subset (Ico_subset_Ico (by omega) le_rfl)
    omega
  have split : ∀ t, t ≤ N → ∑ s ∈ range t, l s + ∑ s ∈ Ico t N, l s = L := by
    intro t ht; rw [hLdef]; exact sum_range_add_sum_Ico _ ht
  have main : ∀ K, K ≤ N → ∑ t ∈ range K, D t ≤ Pf L (∑ s ∈ range K, l s) := by
    intro K
    induction K with
    | zero => intro _; simp [Pf]
    | succ K ih =>
      intro hK
      have ih' := ih (by omega)
      have hfw := fwd K (by omega)
      have hbw := bwd (N - K) K (by omega) (by omega)
      have hs1 := split K (by omega)
      have hs2 := split (K+1) (by omega)
      rw [sum_range_succ] at hfw hs2 ⊢
      rw [sum_range_succ]
      by_cases hlK : l K = 0
      · have h2 : D K = 0 := by
          rcases hz K (by omega) hlK with h | h
          · exact h
          · omega
        rw [hlK, h2]; simpa using ih'
      · have := Pf_incr L (∑ s ∈ range K, l s) (∑ s ∈ range K, l s + l K) (by omega) (by omega)
        have hm : D K ≤ min (∑ s ∈ range K, l s + l K) (L - ∑ s ∈ range K, l s) := by
          apply le_min <;> omega
        omega
  have h1 := main N le_rfl
  have h2 := Pf_total L
  rw [← hLdef] at h1
  omega

lemma oneSided (x l : ℕ → ℕ) (n K : ℕ) (hx0 : x 0 = 0)
    (hf : ∀ t < K, x (t+1) ≤ x t + l t)
    (hp : ∀ t < K, l t = 0 → l (t+1) = 0 → x (t+1) = 0 ∨ n ≤ x (t+1))
    (hL : ∑ t ∈ range (K+1), l t < n) :
    ∑ t ∈ range (K+1), x t ≤ (∑ t ∈ range (K+1), l t) ^ 2 := by
  have pre : ∀ k, k ≤ K → x k ≤ ∑ t ∈ range k, l t := by
    intro k
    induction k with
    | zero => intro _; simp [hx0]
    | succ k ih =>
      intro hk
      have := ih (by omega); have := hf k (by omega)
      rw [sum_range_succ]; omega
  have mono : ∀ k, k ≤ K + 1 → ∑ t ∈ range k, l t ≤ ∑ t ∈ range (K+1), l t := by
    intro k hk
    exact sum_le_sum_of_subset (range_subset_range.mpr hk)
  have inv : ∀ k, k ≤ K → ∑ t ∈ range (k+1), x t ≤
      (∑ t ∈ range k, l t) * (∑ t ∈ range (k+1), l t) := by
    intro k
    induction k with
    | zero => intro _; simp [hx0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hx := pre (k+1) hk
      have hm := mono (k+2) (by omega)
      rw [sum_range_succ (fun t => x t) (k+1)]
      rw [sum_range_succ (fun t => l t) (k+1)] at hm ⊢
      rw [sum_range_succ (fun t => l t) k] at hx ih' hm ⊢
      set P := ∑ t ∈ range k, l t
      by_cases h1 : l (k+1) = 0
      · rw [h1]
        by_cases h0 : l k = 0
        · have : x (k+1) = 0 := by
            rcases hp k (by omega) h0 h1 with h | h
            · exact h
            · omega
          rw [this, h0]; simp only [add_zero] at ih' ⊢; rw [h0] at ih'; simpa using ih'
        · have : 1 ≤ l k := Nat.one_le_iff_ne_zero.mpr h0
          simp only [add_zero]
          nlinarith
      · have : 1 ≤ l (k+1) := Nat.one_le_iff_ne_zero.mpr h1
        nlinarith
  have h := inv K le_rfl
  have : ∑ t ∈ range K, l t ≤ ∑ t ∈ range (K+1), l t := mono K (by omega)
  calc _ ≤ _ := h
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ this


lemma pair_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ t ∈ range (2*m), f t = ∑ s ∈ range m, (f (2*s) + f (2*s+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma rot_sum (f : ℕ → ℕ) (N p : ℕ) (hp : p < N) :
    ∑ u ∈ range N, f ((p+u)%N) = ∑ t ∈ range N, f t := by
  have e1 : N = (N - p) + p := by omega
  have h1 := sum_range_add (fun u => f ((p+u)%N)) (N-p) p
  have h2 := sum_range_add f p (N-p)
  rw [← e1] at h1
  rw [show p + (N-p) = N by omega] at h2
  rw [h1, h2, add_comm (∑ x ∈ range p, f x)]
  congr 1
  · apply sum_congr rfl; intro u hu; simp at hu
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]
  · apply sum_congr rfl; intro u hu; simp at hu
    congr 1
    rw [show p + (N - p + u) = u + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma core_open (m n : ℕ) (x l : ℕ → ℕ) (p : ℕ) (hp : p < 2*m) (hx0 : x p = 0) (hl0 : l p = 0)
    (hf : ∀ t, t+1 < 2*m → x (t+1) ≤ x t + l t)
    (hbk : ∀ t, t+1 < 2*m → x t ≤ x (t+1) + l (t+1))
    (hpure : ∀ t, t+1 < 2*m → l t = 0 → l (t+1) = 0 →
      (x t = 0 ∨ n ≤ x t) ∧ (x (t+1) = 0 ∨ n ≤ x (t+1)))
    (hL : ∑ t ∈ range (2*m), l t < n) :
    ∑ t ∈ range (2*m), x t ≤ (∑ t ∈ range (2*m), l t)^2 := by
  -- forward part
  have F := oneSided (fun u => x (p+u)) (fun u => l (p+u)) n (2*m-1-p) (by simpa using hx0)
    (fun t ht => hf (p+t) (by omega))
    (fun t ht h1 h2 => (hpure (p+t) (by omega) h1 h2).2)
    (by
      have : ∑ t ∈ range (2*m-1-p+1), l (p+t) ≤ ∑ t ∈ range (2*m), l t := by
        rw [show 2*m-1-p+1 = 2*m - p by omega, ← sum_Ico_eq_sum_range]
        exact sum_le_sum_of_subset (fun z hz => by simp at hz ⊢; omega)
      omega)
  have eF : ∀ g : ℕ → ℕ, ∑ t ∈ range (2*m-1-p+1), g (p+t) = ∑ t ∈ Ico p (2*m), g t := by
    intro g; rw [sum_Ico_eq_sum_range, show 2*m-1-p+1 = 2*m - p by omega]
  rw [eF x, eF l] at F
  -- backward part
  have B := oneSided (fun u => x (p-u)) (fun u => l (p-u)) n p (by simpa using hx0)
    (fun t ht => by
      have := hbk (p-(t+1)) (by omega)
      rw [show p - (t+1) + 1 = p - t by omega] at this
      exact this)
    (fun t ht h1 h2 => by
      have := (hpure (p-(t+1)) (by omega) h2 (by rw [show p - (t+1) + 1 = p - t by omega]; exact h1)).1
      exact this)
    (by
      have : ∑ t ∈ range (p+1), l (p-t) ≤ ∑ t ∈ range (2*m), l t := by
        have := sum_range_reflect l (p+1)
        rw [show (∑ j ∈ range (p+1), l (p+1-1-j)) = ∑ t ∈ range (p+1), l (p-t) from
          sum_congr rfl (fun j _ => by rw [show p+1-1-j = p-j by omega])] at this
        rw [this]
        exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      omega)
  have eB : ∀ g : ℕ → ℕ, ∑ t ∈ range (p+1), g (p-t) = ∑ t ∈ range (p+1), g t := by
    intro g
    have := sum_range_reflect g (p+1)
    rw [← this]; apply sum_congr rfl; intro j _; rw [show p+1-1-j = p-j by omega]
  rw [eB x, eB l] at B
  have sx := sum_range_add_sum_Ico x hp.le
  have sl := sum_range_add_sum_Ico l hp.le
  simp only [sum_range_succ, hx0, hl0, add_zero] at B
  rw [← sx, ← sl, add_sq]
  have := Nat.zero_le (2 * (∑ k ∈ range p, l k) * ∑ k ∈ Ico p (2 * m), l k)
  linarith

lemma openNum (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (x y : ℕ → ℕ)
    (ha : ∀ t < 2*m, x t + y t ≤ n)
    (hb1 : ∀ t, t+1 < 2*m → y t + x (t+1) ≤ n)
    (hb2 : ∀ t, t+1 < 2*m → x t + y (t+1) ≤ n)
    (hc : ∀ t, t+1 < 2*m → x t + y t = n → x (t+1) + y (t+1) = n →
      (x t = 0 ∨ y t = 0) ∧ (x (t+1) = 0 ∨ y (t+1) = 0))
    (hbal : ∑ t ∈ range (2*m), x t = ∑ t ∈ range (2*m), y t) :
    m + ∑ t ∈ range (2*m), x t + ∑ t ∈ range (2*m), y t ≤ 2*m*n := by
  set l : ℕ → ℕ := fun t => n - (x t + y t) with hl
  have htot : ∑ t ∈ range (2*m), x t + ∑ t ∈ range (2*m), y t + ∑ t ∈ range (2*m), l t
      = 2*m*n := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ => n) (fun t ht => by simp at ht; have := ha t ht; simp [hl]; omega)]
    simp
  by_contra hcon
  have he : ∑ t ∈ range (2*m), l t < m := by omega
  obtain ⟨s, hs, hls⟩ : ∃ s < m, l (2*s) = 0 ∧ l (2*s+1) = 0 := by
    by_contra hno
    push_neg at hno
    have : ∑ s ∈ range m, 1 ≤ ∑ s ∈ range m, (l (2*s) + l (2*s+1)) := by
      apply sum_le_sum; intro s hs; simp at hs
      by_cases h0 : l (2*s) = 0
      · have := hno s hs h0; omega
      · omega
    rw [← pair_sum] at this
    simp at this
    omega
  have hp : 2*s+1 < 2*m := by omega
  have hpur := hc (2*s) hp (by simp [hl] at hls; have := ha (2*s) (by omega); omega)
    (by simp [hl] at hls; have := ha (2*s+1) (by omega); omega)
  have hf : ∀ t, t+1 < 2*m → x (t+1) ≤ x t + l t := by
    intro t ht; have := hb1 t ht; have := ha t (by omega); simp only [hl]; omega
  have hbk : ∀ t, t+1 < 2*m → x t ≤ x (t+1) + l (t+1) := by
    intro t ht; have := hb2 t ht; have := ha (t+1) ht; simp only [hl]; omega
  have hf' : ∀ t, t+1 < 2*m → y (t+1) ≤ y t + l t := by
    intro t ht; have := hb2 t ht; have := ha t (by omega); simp only [hl]; omega
  have hbk' : ∀ t, t+1 < 2*m → y t ≤ y (t+1) + l (t+1) := by
    intro t ht; have := hb1 t ht; have := ha (t+1) ht; simp only [hl]; omega
  have hpx : ∀ t, t+1 < 2*m → l t = 0 → l (t+1) = 0 →
      (x t = 0 ∨ n ≤ x t) ∧ (x (t+1) = 0 ∨ n ≤ x (t+1)) := by
    intro t ht h1 h2
    simp only [hl] at h1 h2
    have := ha t (by omega); have := ha (t+1) ht
    have := hc t ht (by omega) (by omega)
    omega
  have hpy : ∀ t, t+1 < 2*m → l t = 0 → l (t+1) = 0 →
      (y t = 0 ∨ n ≤ y t) ∧ (y (t+1) = 0 ∨ n ≤ y (t+1)) := by
    intro t ht h1 h2
    simp only [hl] at h1 h2
    have := ha t (by omega); have := ha (t+1) ht
    have := hc t ht (by omega) (by omega)
    omega
  set e := ∑ t ∈ range (2*m), l t with he_def
  have h1 : (e+1)*(e+1) ≤ m*m := Nat.mul_le_mul (by omega) (by omega)
  have h2 : m*m ≤ m*n := Nat.mul_le_mul le_rfl hmn
  rcases hpur.1 with hx | hy
  · have := core_open m n x l (2*s) (by omega) hx hls.1 hf hbk hpx (by omega)
    nlinarith
  · have := core_open m n y l (2*s) (by omega) hy hls.1 hf' hbk' hpy (by omega)
    nlinarith

lemma succ_mod (N q : ℕ) (hN : 1 < N) : (q + 1) % N = (q % N + 1) % N := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) hN]

lemma torNum (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (x y : ℕ → ℕ)
    (ha : ∀ t < 2*m, x t + y t ≤ n)
    (hb1 : ∀ t < 2*m, y t + x ((t+1) % (2*m)) ≤ n)
    (hb2 : ∀ t < 2*m, x t + y ((t+1) % (2*m)) ≤ n)
    (hc : ∀ t < 2*m, x t + y t = n → x t = 0 ∨ y t = 0)
    (hbal : ∑ t ∈ range (2*m), x t = ∑ t ∈ range (2*m), y t) :
    2*m + ∑ t ∈ range (2*m), x t + ∑ t ∈ range (2*m), y t ≤ 2*m*n := by
  set l : ℕ → ℕ := fun t => n - (x t + y t) with hl
  have htot : ∑ t ∈ range (2*m), x t + ∑ t ∈ range (2*m), y t + ∑ t ∈ range (2*m), l t
      = 2*m*n := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ => n) (fun t ht => by simp at ht; have := ha t ht; simp [hl]; omega)]
    simp
  by_contra hcon
  set e := ∑ t ∈ range (2*m), l t with he_def
  have he : e < 2*m := by omega
  obtain ⟨p, hp, hlp⟩ : ∃ p < 2*m, l p = 0 := by
    by_contra hno
    push_neg at hno
    have : ∑ s ∈ range (2*m), 1 ≤ e := by
      apply sum_le_sum; intro s hs; simp at hs
      have := hno s hs; omega
    simp at this
    omega
  have hN : 1 < 2*m := by omega
  -- generic segment argument for a color z with z p = 0
  have gen : ∀ z w : ℕ → ℕ, (∀ t < 2*m, z t + w t ≤ n) →
      (∀ t < 2*m, w t + z ((t+1) % (2*m)) ≤ n) →
      (∀ t < 2*m, z t + w ((t+1) % (2*m)) ≤ n) →
      (∀ t < 2*m, z t + w t = n → z t = 0 ∨ w t = 0) →
      (∀ t, l t = n - (z t + w t)) → z p = 0 →
      4 * ∑ t ∈ range (2*m), z t ≤ (e + 1)^2 := by
    intro z w hza hzb1 hzb2 hzc hzl hz0
    have S := seg_lemma (fun u => z ((p+u) % (2*m))) (fun u => l ((p+u) % (2*m))) (2*m) n
      (by simpa [Nat.mod_eq_of_lt hp] using hz0)
      (by rw [show p + 2*m = p + 1*(2*m) by ring, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hp]; exact hz0)
      (by rw [show p + 2*m = p + 1*(2*m) by ring, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hp]; exact hlp)
      (fun t ht => by
        have hq : (p+t) % (2*m) < 2*m := Nat.mod_lt _ (by omega)
        rw [show p + (t+1) = (p+t) + 1 by ring, succ_mod _ _ hN]
        have := hzb1 _ hq; have := hza _ hq; rw [hzl]; omega)
      (fun t ht => by
        have hq : (p+t) % (2*m) < 2*m := Nat.mod_lt _ (by omega)
        rw [show p + (t+1) = (p+t) + 1 by ring, succ_mod _ _ hN]
        have hq' : ((p+t) % (2*m) + 1) % (2*m) < 2*m := Nat.mod_lt _ (by omega)
        have := hzb2 _ hq; have := hza _ hq'; rw [hzl]; omega)
      (fun t ht h0 => by
        have hq : (p+t) % (2*m) < 2*m := Nat.mod_lt _ (by omega)
        rw [hzl] at h0
        have := hza _ hq
        have := hzc _ hq (by omega)
        omega)
      (by rw [rot_sum l (2*m) p hp]; omega)
    rw [rot_sum _ (2*m) p hp, rot_sum l (2*m) p hp] at S
    exact S
  have hlp' := hlp
  simp only [hl] at hlp'
  have hpur := hc p hp (by have := ha p hp; omega)
  have h2mn : 2*m*n = 2*(m*n) := by ring
  have heven : e % 2 = 0 := by omega
  have he2 : e + 2 ≤ 2*m := by omega
  have h1 : (e+2)*(e+2) ≤ (2*m)*(2*m) := Nat.mul_le_mul he2 he2
  have h2 : m*m ≤ m*n := Nat.mul_le_mul le_rfl hmn
  rcases hpur with hx | hy
  · have := gen x y ha hb1 hb2 hc (fun t => rfl) hx
    nlinarith
  · have := gen y x (fun t ht => by have := ha t ht; omega) hb2 hb1
      (fun t ht h => (hc t ht (by omega)).symm) (fun t => by simp only [hl]; ring_nf) hy
    nlinarith

def rB (T : Finset (ℕ × ℕ)) (t : ℕ) : ℕ := (T.filter (fun p => p.1 = t ∧ p.1 % 2 = p.2 % 2)).card
def rW (T : Finset (ℕ × ℕ)) (t : ℕ) : ℕ := (T.filter (fun p => p.1 = t ∧ p.1 % 2 ≠ p.2 % 2)).card

lemma cnt_le (U : Finset (ℕ × ℕ)) (n : ℕ) (h2 : ∀ p ∈ U, p.2 < 2*n)
    (hinj : ∀ p ∈ U, ∀ q ∈ U, p.2/2 = q.2/2 → p = q) : U.card ≤ n := by
  calc U.card ≤ (range n).card :=
        card_le_card_of_injOn (fun p => p.2/2)
          (by intro p hp; simp; have := h2 p hp; omega)
          (by intro p hp q hq h; exact hinj p hp q hq h)
    _ = n := card_range n

lemma two_le (T : Finset (ℕ × ℕ)) (n : ℕ) (hT : ∀ p ∈ T, p.2 < 2*n)
    (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ p ∈ T, P p → Q p → False)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, (P p ∨ Q p) → (P q ∨ Q q) → p.2/2 = q.2/2 → p = q) :
    (T.filter P).card + (T.filter Q).card ≤ n := by
  have hd : Disjoint (T.filter P) (T.filter Q) := by
    rw [disjoint_filter]; intro p hp h1 h2; exact hdisj p hp h1 h2
  rw [← card_union_of_disjoint hd]
  apply cnt_le
  · intro p hp; simp at hp; rcases hp with h | h <;> exact hT p h.1
  · intro p hp q hq h; simp at hp hq
    exact hinj p (hp.elim (·.1) (·.1)) q (hq.elim (·.1) (·.1))
      (hp.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
      (hq.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)) h

def Ind (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p.1 - q.1 + (q.1 - p.1) + (p.2 - q.2 + (q.2 - p.2)) ≠ 1

lemma hrow_of (T : Finset (ℕ × ℕ)) (hind : Ind T) :
    ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2/2 = q.2/2 → p = q := by
  intro p hp q hq h1 h2
  by_contra hne
  have : p.2 ≠ q.2 := fun h => hne (Prod.ext h1 h)
  exact hind p hp q hq (by omega)

lemma row_le (T : Finset (ℕ × ℕ)) (n t : ℕ) (hT : ∀ p ∈ T, p.2 < 2*n) (hind : Ind T) :
    rW T t + rB T t ≤ n := by
  unfold rW rB
  apply two_le T n hT
  · intro p _ h1 h2; exact h1.2 (h2.2)
  · intro p hp q hq h1 h2 h3
    exact hrow_of T hind p hp q hq (by omega) h3

lemma adj_le (T : Finset (ℕ × ℕ)) (n t1 t2 : ℕ) (hT : ∀ p ∈ T, p.2 < 2*n) (hind : Ind T)
    (hpar : t1 % 2 ≠ t2 % 2)
    (hcol : ∀ p ∈ T, ∀ q ∈ T, p.1 = t1 → q.1 = t2 → p.2 ≠ q.2) :
    rB T t1 + rW T t2 ≤ n := by
  unfold rW rB
  apply two_le T n hT
  · intro p _ h1 h2; omega
  · intro p hp q hq h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hrow_of T hind p hp q hq (by omega) h3
    · have := hcol p hp q hq h1.1 h2.1
      exfalso; omega
    · have := hcol q hq p hp h2.1 h1.1
      exfalso; omega
    · exact hrow_of T hind p hp q hq (by omega) h3

lemma rowcard (T : Finset (ℕ × ℕ)) (t : ℕ) :
    ((T.filter (fun p => p.1 = t)).image Prod.snd).card = rW T t + rB T t := by
  rw [card_image_of_injOn]
  · unfold rW rB
    rw [add_comm, ← card_filter_add_card_filter_not (s := T.filter (fun p => p.1 = t))
      (fun p => p.1 % 2 = p.2 % 2), filter_filter, filter_filter]
  · intro p hp q hq h
    simp at hp hq
    exact Prod.ext (by rw [hp.2, hq.2]) h

lemma memC (T : Finset (ℕ × ℕ)) (t c : ℕ) :
    c ∈ (T.filter (fun p => p.1 = t)).image Prod.snd ↔ (t, c) ∈ T := by
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, h1⟩, h2⟩; rw [← h1, ← h2]; exact hp
  · intro h; exact ⟨(t,c), ⟨h, rfl⟩, rfl⟩

lemma alt_par (P : ℕ → Prop) (N : ℕ) (h : ∀ c, c+1 < N → (P c ↔ ¬ P (c+1))) :
    ∀ c c', c < N → c' < N → P c → P c' → c % 2 = c' % 2 := by
  have key : ∀ c, c < N → (P c ↔ (c % 2 = 0 ↔ P 0)) := by
    intro c
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      have ih' := ih (by omega)
      have h' := h c hc
      clear ih
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h0
      · have e : (c+1) % 2 = 1 := by omega
        rw [e]; rw [h0] at ih'
        by_cases hc1 : P (c+1) <;> by_cases hp0 : P 0 <;> by_cases hpc : P c <;> simp_all
      · have e : (c+1) % 2 = 0 := by omega
        rw [e]; rw [h0] at ih'
        by_cases hc1 : P (c+1) <;> by_cases hp0 : P 0 <;> by_cases hpc : P c <;> simp_all
  intro c c' hc hc' h1 h2
  have k1 := (key c hc).1 h1
  have k2 := (key c' hc').1 h2
  rcases Nat.mod_two_eq_zero_or_one c with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one c' with b | b <;> simp_all

lemma cover (A B : Finset ℕ) (N : ℕ) (hA : A ⊆ range N) (hB : B ⊆ range N)
    (hd : Disjoint A B) (hc : A.card + B.card = N) : ∀ c < N, c ∈ A ∨ c ∈ B := by
  have : A ∪ B = range N := by
    apply eq_of_subset_of_card_le (union_subset hA hB)
    rw [card_union_of_disjoint hd, card_range]; omega
  intro c hc
  have : c ∈ A ∪ B := by rw [this]; simpa using hc
  simpa using this

lemma pure_of_par (T : Finset (ℕ × ℕ)) (t : ℕ)
    (h : ∀ c c', (t, c) ∈ T → (t, c') ∈ T → c % 2 = c' % 2) : rW T t = 0 ∨ rB T t = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hne.1)
  obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hne.2)
  simp only [mem_filter] at hp hq
  have e1 : p = (t, p.2) := Prod.ext hp.2.1 rfl
  have e2 : q = (t, q.2) := Prod.ext hq.2.1 rfl
  have := h p.2 q.2 (e1 ▸ hp.1) (e2 ▸ hq.1)
  omega

lemma alt_from_cover (A B : Finset ℕ) (N : ℕ) (hcov : ∀ c < N, c ∈ A ∨ c ∈ B)
    (hA : ∀ c, c ∈ A → c+1 ∉ A) (hB : ∀ c, c ∈ B → c+1 ∉ B) :
    ∀ c, c+1 < N → (c ∈ A ↔ ¬ (c+1) ∈ A) := by
  intro c hc
  constructor
  · exact hA c
  · intro h
    rcases hcov (c+1) hc with h1 | h1
    · exact absurd h1 h
    · rcases hcov c (by omega) with h2 | h2
      · exact h2
      · exact absurd h1 (hB c h2)

lemma rowset_sub (T : Finset (ℕ × ℕ)) (N t : ℕ) (hT2 : ∀ p ∈ T, p.2 < 2*N) :
    (T.filter (fun p => p.1 = t)).image Prod.snd ⊆ range (2*N) := by
  intro c hc
  rw [memC] at hc
  have := hT2 _ hc
  simpa using this

lemma pure_pair (T : Finset (ℕ × ℕ)) (N t : ℕ) (hT2 : ∀ p ∈ T, p.2 < 2*N) (hind : Ind T)
    (h1 : rW T t + rB T t = N) (h2 : rW T (t+1) + rB T (t+1) = N) :
    (rW T t = 0 ∨ rB T t = 0) ∧ (rW T (t+1) = 0 ∨ rB T (t+1) = 0) := by
  set A := (T.filter (fun p => p.1 = t)).image Prod.snd with hAdef
  set B := (T.filter (fun p => p.1 = t+1)).image Prod.snd with hBdef
  have hAs : A ⊆ range (2*N) := rowset_sub T N t hT2
  have hBs : B ⊆ range (2*N) := rowset_sub T N (t+1) hT2
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro c ha hb
    rw [hAdef, memC] at ha; rw [hBdef, memC] at hb
    exact hind _ ha _ hb (by simp)
  have hcA : A.card = rW T t + rB T t := rowcard T t
  have hcB : B.card = rW T (t+1) + rB T (t+1) := rowcard T (t+1)
  have hcov := cover A B (2*N) hAs hBs hd (by omega)
  have hAh : ∀ c, c ∈ A → c+1 ∉ A := by
    intro c ha hb; rw [hAdef, memC] at ha hb; exact hind _ ha _ hb (by simp)
  have hBh : ∀ c, c ∈ B → c+1 ∉ B := by
    intro c ha hb; rw [hBdef, memC] at ha hb; exact hind _ ha _ hb (by simp)
  have hcov' : ∀ c < 2*N, c ∈ B ∨ c ∈ A := fun c hc => (hcov c hc).symm
  have aA := alt_par (fun c => c ∈ A) (2*N) (alt_from_cover A B (2*N) hcov hAh hBh)
  have aB := alt_par (fun c => c ∈ B) (2*N) (alt_from_cover B A (2*N) hcov' hBh hAh)
  constructor
  · apply pure_of_par
    intro c c' hc hc'
    have e1 : c ∈ A := by rw [hAdef, memC]; exact hc
    have e2 : c' ∈ A := by rw [hAdef, memC]; exact hc'
    exact aA c c' (by simpa using hAs e1) (by simpa using hAs e2) e1 e2
  · apply pure_of_par
    intro c c' hc hc'
    have e1 : c ∈ B := by rw [hBdef, memC]; exact hc
    have e2 : c' ∈ B := by rw [hBdef, memC]; exact hc'
    exact aB c c' (by simpa using hBs e1) (by simpa using hBs e2) e1 e2

def sh (N a : ℕ) : ℕ := if a = 0 then 2*N-1 else a-1

lemma pure_tor (T : Finset (ℕ × ℕ)) (N t : ℕ) (hN : 0 < N) (hT2 : ∀ p ∈ T, p.2 < 2*N) (hind : Ind T)
    (hwr : ∀ p ∈ T, p.2 = 2*N-1 → (p.1, 0) ∉ T)
    (h1 : rW T t + rB T t = N) : rW T t = 0 ∨ rB T t = 0 := by
  set A := (T.filter (fun p => p.1 = t)).image Prod.snd with hAdef
  set B := A.image (sh N) with hBdef
  have hAs : A ⊆ range (2*N) := rowset_sub T N t hT2
  have hcA : A.card = rW T t + rB T t := rowcard T t
  have hAh : ∀ c, c ∈ A → c+1 ∉ A := by
    intro c ha hb; rw [hAdef, memC] at ha hb; exact hind _ ha _ hb (by simp)
  have hAlt : ∀ c ∈ A, c < 2*N := fun c hc => by simpa using hAs hc
  have hBs : B ⊆ range (2*N) := by
    intro c hc; rw [hBdef, mem_image] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    have := hAlt a ha
    simp only [mem_range, sh]; split_ifs <;> omega
  have hcB : B.card = A.card := by
    rw [hBdef]; apply card_image_of_injOn
    intro a ha b hb h
    have := hAlt a ha; have := hAlt b hb
    simp only [sh] at h; split_ifs at h <;> omega
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro c ha hb
    rw [hBdef, mem_image] at hb
    obtain ⟨a, ha', hac⟩ := hb
    have := hAlt a ha'
    simp only [sh] at hac
    split_ifs at hac with h0
    · subst h0
      rw [hAdef, memC] at ha ha'
      exact hwr _ ha (by simp; omega) (by rw [← hac]; exact ha')
    · have : c + 1 = a := by omega
      exact hAh c ha (this ▸ ha')
  have hcov := cover A B (2*N) hAs hBs hd (by omega)
  have hBh : ∀ c, c ∈ B → c+1 ∉ B := by
    intro c hc hc1
    rw [hBdef, mem_image] at hc hc1
    obtain ⟨a, ha, rfl⟩ := hc
    obtain ⟨b, hb, hb'⟩ := hc1
    have := hAlt a ha; have := hAlt b hb
    have hal : a < 2*N := hAlt a ha
    have hbl : b < 2*N := hAlt b hb
    unfold sh at hb'
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · rw [if_pos ha0, if_pos hb0] at hb'; omega
      · rw [if_pos ha0, if_neg hb0] at hb'; omega
    · by_cases hb0 : b = 0
      · rw [if_neg ha0, if_pos hb0] at hb'
        have haN : a = 2*N-1 := by omega
        subst hb0
        rw [hAdef, memC] at ha hb
        exact hwr _ ha (by simp; omega) hb
      · rw [if_neg ha0, if_neg hb0] at hb'
        have : a + 1 = b := by omega
        exact hAh a ha (this ▸ hb)
  have aA := alt_par (fun c => c ∈ A) (2*N) (alt_from_cover A B (2*N) hcov hAh hBh)
  apply pure_of_par
  intro c c' hc hc'
  have e1 : c ∈ A := by rw [hAdef, memC]; exact hc
  have e2 : c' ∈ A := by rw [hAdef, memC]; exact hc'
  exact aA c c' (hAlt c e1) (hAlt c' e2) e1 e2

lemma sumB (T : Finset (ℕ × ℕ)) (M : ℕ) (hT1 : ∀ p ∈ T, p.1 < 2*M) :
    ∑ t ∈ range (2*M), rB T t = (T.filter (fun p => p.1 % 2 = p.2 % 2)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (2*M))]
  · apply sum_congr rfl; intro t _; unfold rB; rw [filter_filter]
    congr 1; apply filter_congr; intro p _; tauto
  · intro p hp; simp at hp; simpa using hT1 p hp.1

lemma sumW (T : Finset (ℕ × ℕ)) (M : ℕ) (hT1 : ∀ p ∈ T, p.1 < 2*M) :
    ∑ t ∈ range (2*M), rW T t = (T.filter (fun p => p.1 % 2 ≠ p.2 % 2)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (2*M))]
  · apply sum_congr rfl; intro t _; unfold rW; rw [filter_filter]
    congr 1; apply filter_congr; intro p _; tauto
  · intro p hp; simp at hp; simpa using hT1 p hp.1

lemma cardBW (T : Finset (ℕ × ℕ)) :
    T.card = (T.filter (fun p => p.1 % 2 = p.2 % 2)).card +
      (T.filter (fun p => p.1 % 2 ≠ p.2 % 2)).card :=
  (card_filter_add_card_filter_not _).symm

lemma ub_open (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) (T : Finset (ℕ × ℕ))
    (hT1 : ∀ p ∈ T, p.1 < 2*M) (hT2 : ∀ p ∈ T, p.2 < 2*N) (hind : Ind T)
    (hbal : (T.filter (fun p => p.1 % 2 = p.2 % 2)).card =
      (T.filter (fun p => p.1 % 2 ≠ p.2 % 2)).card) :
    T.card ≤ 2*(M*(N-1) + M/2) := by
  have key := openNum M N hM hMN (rB T) (rW T)
    (fun t _ => by have := row_le T N t hT2 hind; omega)
    (fun t ht => by
      have := adj_le T N (t+1) t hT2 hind (by omega) (fun p hp q hq h1 h2 he =>
        hind p hp q hq (by omega))
      omega)
    (fun t ht => adj_le T N t (t+1) hT2 hind (by omega) (fun p hp q hq h1 h2 he =>
        hind p hp q hq (by omega)))
    (fun t ht e1 e2 => by
      have := pure_pair T N t hT2 hind (by omega) (by omega)
      omega)
    (by rw [sumB T M hT1, sumW T M hT1, hbal])
  rw [sumB T M hT1, sumW T M hT1] at key
  have hc := cardBW T
  have e : M * (N-1) = M*N - M := Nat.mul_sub_one M N
  have h3 : M ≤ M * N := Nat.le_mul_of_pos_right M (by omega)
  have h4 : 2*M*N = 2*(M*N) := by ring
  omega

lemma ub_tor (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) (T : Finset (ℕ × ℕ))
    (hT1 : ∀ p ∈ T, p.1 < 2*M) (hT2 : ∀ p ∈ T, p.2 < 2*N) (hind : Ind T)
    (hwr : ∀ p ∈ T, p.2 = 2*N-1 → (p.1, 0) ∉ T)
    (hwc : ∀ p ∈ T, p.1 = 2*M-1 → (0, p.2) ∉ T)
    (hbal : (T.filter (fun p => p.1 % 2 = p.2 % 2)).card =
      (T.filter (fun p => p.1 % 2 ≠ p.2 % 2)).card) :
    T.card ≤ 2*M*(N-1) := by
  have hb1 : ∀ t < 2*M, rW T t + rB T ((t+1) % (2*M)) ≤ N := by
    intro t ht
    by_cases h : t + 1 < 2*M
    · rw [Nat.mod_eq_of_lt h]
      have := adj_le T N (t+1) t hT2 hind (by omega) (fun p hp q hq h1 h2 he =>
        hind p hp q hq (by omega))
      omega
    · rw [show t + 1 = 2*M by omega, Nat.mod_self]
      have := adj_le T N 0 t hT2 hind (by omega) (fun p hp q hq h1 h2 he => by
        apply hwc q hq (by omega)
        have : p = (0, q.2) := Prod.ext h1 he
        rw [← this]; exact hp)
      omega
  have hb2 : ∀ t < 2*M, rB T t + rW T ((t+1) % (2*M)) ≤ N := by
    intro t ht
    by_cases h : t + 1 < 2*M
    · rw [Nat.mod_eq_of_lt h]
      exact adj_le T N t (t+1) hT2 hind (by omega) (fun p hp q hq h1 h2 he =>
        hind p hp q hq (by omega))
    · rw [show t + 1 = 2*M by omega, Nat.mod_self]
      exact adj_le T N t 0 hT2 hind (by omega) (fun p hp q hq h1 h2 he => by
        apply hwc p hp (by omega)
        have : q = (0, p.2) := Prod.ext h2 he.symm
        rw [← this]; exact hq)
  have key := torNum M N hM hMN (rB T) (rW T)
    (fun t _ => by have := row_le T N t hT2 hind; omega)
    hb1 hb2
    (fun t ht e1 => by
      have := pure_tor T N t (by omega) hT2 hind hwr (by omega)
      omega)
    (by rw [sumB T M hT1, sumW T M hT1, hbal])
  rw [sumB T M hT1, sumW T M hT1] at key
  have hc := cardBW T
  have e : M * (N-1) = M*N - M := Nat.mul_sub_one M N
  have h3 : M ≤ M * N := Nat.le_mul_of_pos_right M (by omega)
  have h4 : 2*M*N = 2*(M*N) := by ring
  have h5 : 2*M*(N-1) = 2*(M*(N-1)) := by ring
  omega

def toN {m n : ℕ} (s : Finset (Grid m n)) : Finset (ℕ × ℕ) :=
  s.image (fun x => (x.1.val, x.2.val))

lemma toN_injf (m n : ℕ) : Function.Injective (fun x : Grid m n => (x.1.val, x.2.val)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma toN_card {m n : ℕ} (s : Finset (Grid m n)) : (toN s).card = s.card :=
  card_image_of_injective _ (toN_injf m n)

lemma toN_black {m n : ℕ} (s : Finset (Grid m n)) :
    ((toN s).filter (fun p => p.1 % 2 = p.2 % 2)).card = countColor s true := by
  unfold toN countColor
  rw [filter_image, card_image_of_injective _ (toN_injf m n)]
  congr 1; apply filter_congr; intro x _; simp [parity]

lemma toN_white {m n : ℕ} (s : Finset (Grid m n)) :
    ((toN s).filter (fun p => p.1 % 2 ≠ p.2 % 2)).card = countColor s false := by
  unfold toN countColor
  rw [filter_image, card_image_of_injective _ (toN_injf m n)]
  congr 1; apply filter_congr; intro x _; simp [parity]

lemma toN_b1 {m n : ℕ} (s : Finset (Grid m n)) : ∀ p ∈ toN s, p.1 < 2*m := by
  intro p hp; unfold toN at hp; rw [mem_image] at hp
  obtain ⟨x, _, rfl⟩ := hp; exact x.1.2

lemma toN_b2 {m n : ℕ} (s : Finset (Grid m n)) : ∀ p ∈ toN s, p.2 < 2*n := by
  intro p hp; unfold toN at hp; rw [mem_image] at hp
  obtain ⟨x, _, rfl⟩ := hp; exact x.2.2

lemma toN_ind {m n : ℕ} (s : Finset (Grid m n)) (h : independent s) : Ind (toN s) := by
  intro p hp q hq
  unfold toN at hp hq; rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  exact h x hx y hy

lemma next_eq {k : ℕ} (i j : Fin (2*k)) (h : j.val = i.val + 1) : next i = j :=
  Fin.ext (by rw [next_val, ← h, Nat.mod_eq_of_lt j.2])

lemma next_wrap {k : ℕ} (i j : Fin (2*k)) (hi : i.val = 2*k-1) (hj : j.val = 0) : next i = j :=
  Fin.ext (by
    have := i.2
    rw [next_val, hi, hj, show 2*k-1+1 = 2*k by omega, Nat.mod_self])

lemma toN_tind {m n : ℕ} (s : Finset (Grid m n)) (h : torIndependent s) : Ind (toN s) := by
  intro p hp q hq hadj
  unfold toN at hp hq; rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  simp only at hadj
  rcases (by omega : (y.1.val = x.1.val + 1 ∧ y.2.val = x.2.val) ∨
      (x.1.val = y.1.val + 1 ∧ y.2.val = x.2.val) ∨
      (y.1.val = x.1.val ∧ y.2.val = x.2.val + 1) ∨
      (y.1.val = x.1.val ∧ x.2.val = y.2.val + 1)) with c | c | c | c
  · apply (h x hx).1
    have : (next x.1, x.2) = y := Prod.ext (next_eq _ _ c.1) (Fin.ext c.2.symm)
    rw [this]; exact hy
  · apply (h y hy).1
    have : (next y.1, y.2) = x := Prod.ext (next_eq _ _ c.1) (Fin.ext c.2)
    rw [this]; exact hx
  · apply (h x hx).2
    have : (x.1, next x.2) = y := Prod.ext (Fin.ext c.1.symm) (next_eq _ _ c.2)
    rw [this]; exact hy
  · apply (h y hy).2
    have : (y.1, next y.2) = x := Prod.ext (Fin.ext c.1) (next_eq _ _ c.2)
    rw [this]; exact hx

lemma toN_wr {m n : ℕ} (s : Finset (Grid m n)) (h : torIndependent s) :
    ∀ p ∈ toN s, p.2 = 2*n-1 → (p.1, 0) ∉ toN s := by
  intro p hp he hq
  unfold toN at hp hq; rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hxy⟩ := hq
  simp only [Prod.mk.injEq] at hxy he
  apply (h x hx).2
  have : (x.1, next x.2) = y := Prod.ext (Fin.ext hxy.1.symm) (next_wrap _ _ he hxy.2)
  rw [this]; exact hy

lemma toN_wc {m n : ℕ} (s : Finset (Grid m n)) (h : torIndependent s) :
    ∀ p ∈ toN s, p.1 = 2*m-1 → (0, p.2) ∉ toN s := by
  intro p hp he hq
  unfold toN at hp hq; rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hxy⟩ := hq
  simp only [Prod.mk.injEq] at hxy he
  apply (h x hx).1
  have : (next x.1, x.2) = y := Prod.ext (next_wrap _ _ he hxy.1) (Fin.ext hxy.2.symm)
  rw [this]; exact hy

lemma sw_card (T : Finset (ℕ × ℕ)) : (T.image Prod.swap).card = T.card :=
  card_image_of_injective _ Prod.swap_injective

lemma sw_filter (T : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((T.image Prod.swap).filter P).card = (T.filter (fun p => P p.swap)).card := by
  rw [filter_image, card_image_of_injective _ Prod.swap_injective]

lemma sw_ind (T : Finset (ℕ × ℕ)) (h : Ind T) : Ind (T.image Prod.swap) := by
  intro p hp q hq
  rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  have := h x hx y hy
  simp only [Prod.fst_swap, Prod.snd_swap]; omega

lemma sw_bal (T : Finset (ℕ × ℕ))
    (hbal : (T.filter (fun p => p.1 % 2 = p.2 % 2)).card =
      (T.filter (fun p => p.1 % 2 ≠ p.2 % 2)).card) :
    ((T.image Prod.swap).filter (fun p => p.1 % 2 = p.2 % 2)).card =
      ((T.image Prod.swap).filter (fun p => p.1 % 2 ≠ p.2 % 2)).card := by
  rw [sw_filter, sw_filter]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show (T.filter (fun p => p.2 % 2 = p.1 % 2)) = T.filter (fun p => p.1 % 2 = p.2 % 2) from
      filter_congr (fun p _ => eq_comm),
    show (T.filter (fun p => p.2 % 2 ≠ p.1 % 2)) = T.filter (fun p => p.1 % 2 ≠ p.2 % 2) from
      filter_congr (fun p _ => ne_comm)]
  exact hbal

lemma sw_b (T : Finset (ℕ × ℕ)) (A B : ℕ) (h1 : ∀ p ∈ T, p.1 < A) (h2 : ∀ p ∈ T, p.2 < B) :
    (∀ p ∈ T.image Prod.swap, p.1 < B) ∧ (∀ p ∈ T.image Prod.swap, p.2 < A) := by
  constructor <;> intro p hp <;> rw [mem_image] at hp <;> obtain ⟨x, hx, rfl⟩ := hp
  · exact h2 x hx
  · exact h1 x hx

lemma sw_wrap (T : Finset (ℕ × ℕ)) (K : ℕ) (h : ∀ p ∈ T, p.1 = K → (0, p.2) ∉ T) :
    ∀ p ∈ T.image Prod.swap, p.2 = K → (p.1, 0) ∉ T.image Prod.swap := by
  intro p hp he hq
  rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hxy⟩ := hq
  apply h x hx he
  have : y = (0, x.2) := by
    have := congrArg Prod.swap hxy; simpa using this
  rw [← this]; exact hy

lemma sw_wrap' (T : Finset (ℕ × ℕ)) (K : ℕ) (h : ∀ p ∈ T, p.2 = K → (p.1, 0) ∉ T) :
    ∀ p ∈ T.image Prod.swap, p.1 = K → (0, p.2) ∉ T.image Prod.swap := by
  intro p hp he hq
  rw [mem_image] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hxy⟩ := hq
  apply h x hx he
  have : y = (x.1, 0) := by
    have := congrArg Prod.swap hxy; simpa using this
  rw [← this]; exact hy

lemma ub_main_open (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (s : Finset (Grid m n))
    (hi : independent s) (hb : balanced s) :
    s.card ≤ 2*(min m n*(max m n-1)+min m n/2) := by
  have hbal : ((toN s).filter (fun p => p.1 % 2 = p.2 % 2)).card =
      ((toN s).filter (fun p => p.1 % 2 ≠ p.2 % 2)).card := by
    rw [toN_black, toN_white]; exact hb
  rw [← toN_card]
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ub_open m n hm h _ (toN_b1 s) (toN_b2 s) (toN_ind s hi) hbal
  · rw [min_eq_right h, max_eq_left h, ← sw_card]
    have hb' := sw_b _ _ _ (toN_b1 s) (toN_b2 s)
    exact ub_open n m hn h _ hb'.1 hb'.2 (sw_ind _ (toN_ind s hi)) (sw_bal _ hbal)

lemma ub_main_tor (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (s : Finset (Grid m n))
    (hi : torIndependent s) (hb : balanced s) :
    s.card ≤ 2*min m n*(max m n-1) := by
  have hbal : ((toN s).filter (fun p => p.1 % 2 = p.2 % 2)).card =
      ((toN s).filter (fun p => p.1 % 2 ≠ p.2 % 2)).card := by
    rw [toN_black, toN_white]; exact hb
  rw [← toN_card]
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ub_tor m n hm h _ (toN_b1 s) (toN_b2 s) (toN_tind s hi) (toN_wr s hi) (toN_wc s hi) hbal
  · rw [min_eq_right h, max_eq_left h, ← sw_card]
    have hb' := sw_b _ _ _ (toN_b1 s) (toN_b2 s)
    exact ub_tor n m hn h _ hb'.1 hb'.2 (sw_ind _ (toN_tind s hi))
      (sw_wrap _ _ (toN_wc s hi)) (sw_wrap' _ _ (toN_wr s hi)) (sw_bal _ hbal)

def Qb (lo B r c : ℕ) : Bool :=
  decide ((c % 2 = r % 2 ∧ lo ≤ c ∧ c + 2 ≤ B) ∨ (c % 2 ≠ r % 2 ∧ B + 1 ≤ c))

def bO (N r : ℕ) : ℕ :=
  if N % 2 = 0 then (if r % 2 = 0 then N else if r % 4 = 1 then N+1 else N-1)
  else (if r % 2 = 1 then N else if r % 4 = 0 then N-1 else N+1)

def bT (N r : ℕ) : ℕ :=
  if N % 2 = 0 then (if r % 2 = 0 then N else N+1) else (if r % 2 = 0 then N+1 else N)

lemma bO_step (N r : ℕ) : bO N (r+1) ≤ bO N r + 1 ∧ bO N r ≤ bO N (r+1) + 1 := by
  unfold bO; split_ifs <;> omega

lemma bO_par (N r : ℕ) (hN : 0 < N) : bO N r % 2 = r % 2 ∧ bO N r ≤ 2*N := by
  unfold bO; split_ifs <;> omega

lemma bT_close (N r r' : ℕ) (h : r % 2 ≠ r' % 2) : bT N r' ≤ bT N r + 1 ∧ bT N r ≤ bT N r' + 1 := by
  unfold bT; split_ifs <;> omega

lemma bT_par (N r : ℕ) (hN : 0 < N) : bT N r % 2 = r % 2 ∧ bT N r ≤ 2*N := by
  unfold bT; split_ifs <;> omega

lemma Q_vert (lo B B' r r' c : ℕ) (h : Qb lo B r c = true) (h' : Qb lo B' r' c = true)
    (hr : r % 2 ≠ r' % 2) (hB : B' ≤ B + 1 ∧ B ≤ B' + 1) : False := by
  simp only [Qb, decide_eq_true_eq] at h h'
  omega

lemma Q_horiz (lo B r c : ℕ) (h : Qb lo B r c = true) (h' : Qb lo B r (c+1) = true) : False := by
  simp only [Qb, decide_eq_true_eq] at h h'
  omega

lemma Q_zero (B r : ℕ) (h : Qb 1 B r 0 = true) : False := by
  simp only [Qb, decide_eq_true_eq] at h
  omega

lemma Q_open_ind (N r c r' c' : ℕ) (h : Qb 0 (bO N r) r c = true) (h' : Qb 0 (bO N r') r' c' = true)
    (hadj : r - r' + (r' - r) + (c - c' + (c' - c)) = 1) : False := by
  rcases (by omega : (r' = r+1 ∧ c' = c) ∨ (r = r'+1 ∧ c = c') ∨ (r' = r ∧ c' = c+1) ∨
      (r' = r ∧ c = c'+1)) with e | e | e | e
  · rw [e.1, e.2] at h'
    exact Q_vert 0 _ _ r (r+1) c h h' (by omega) (bO_step N r)
  · rw [e.1, e.2] at h
    exact Q_vert 0 _ _ (r'+1) r' c' h h' (by omega) ⟨(bO_step N r').2, (bO_step N r').1⟩
  · rw [e.1, e.2] at h'
    exact Q_horiz 0 _ r c h h'
  · rw [e.1] at h'; rw [e.2] at h
    exact Q_horiz 0 _ r c' h' h

lemma Q_tor_ind (M N r c r' c' : ℕ) (hM : 0 < M) (hr : r < 2*M) (hc : c < 2*N)
    (h : Qb 1 (bT N r) r c = true) (h' : Qb 1 (bT N r') r' c' = true)
    (hcase : (r' = (r+1) % (2*M) ∧ c' = c) ∨ (r' = r ∧ c' = (c+1) % (2*N))) : False := by
  rcases hcase with ⟨e1, e3⟩ | ⟨e3, e2⟩
  · rw [e3] at h'
    by_cases hlt : r + 1 < 2*M
    · rw [Nat.mod_eq_of_lt hlt] at e1; rw [e1] at h'
      exact Q_vert 1 _ _ r (r+1) c h h' (by omega) (bT_close N r (r+1) (by omega))
    · rw [show r + 1 = 2*M by omega, Nat.mod_self] at e1; rw [e1] at h'
      exact Q_vert 1 _ _ r 0 c h h' (by omega) (bT_close N r 0 (by omega))
  · rw [e3] at h'
    by_cases hlt : c + 1 < 2*N
    · rw [Nat.mod_eq_of_lt hlt] at e2; rw [e2] at h'
      exact Q_horiz 1 _ r c h h'
    · rw [show c + 1 = 2*N by omega, Nat.mod_self] at e2; rw [e2] at h'
      exact Q_zero _ r h'

lemma count_lb (S : Finset ℕ) (k : ℕ) (f : ℕ → ℕ) (hf : ∀ j < k, f j ∈ S)
    (inj : ∀ i j, f i = f j → i = j) : k ≤ S.card := by
  calc k = (range k).card := (card_range k).symm
    _ ≤ S.card := card_le_card_of_injOn f (by intro j hj; simp at hj; exact hf j hj)
        (by intro i _ j _ h; exact inj i j h)

lemma rowB0 (N B r : ℕ) (hB : B % 2 = r % 2) (hB2 : B ≤ 2*N) :
    B / 2 ≤ ((range (2*N)).filter (fun c => (Qb 0 B r c && decide (r % 2 = c % 2)) = true)).card := by
  apply count_lb _ _ (fun j => 2*j + r % 2)
  · intro j hj; simp only [mem_filter, mem_range, Bool.and_eq_true, Qb, decide_eq_true_eq]; omega
  · intro i j h; omega

lemma rowB1 (N B r : ℕ) (hB : B % 2 = r % 2) (hB2 : B ≤ 2*N) :
    B / 2 + r % 2 - 1 ≤ ((range (2*N)).filter (fun c => (Qb 1 B r c && decide (r % 2 = c % 2)) = true)).card := by
  apply count_lb _ _ (fun j => 2*j + 2 - r % 2)
  · intro j hj; simp only [mem_filter, mem_range, Bool.and_eq_true, Qb, decide_eq_true_eq]; omega
  · intro i j h; omega

lemma rowW (lo N B r : ℕ) (hB : B % 2 = r % 2) (hB2 : B ≤ 2*N) :
    N - (B + 1) / 2 ≤ ((range (2*N)).filter (fun c => (Qb lo B r c && !decide (r % 2 = c % 2)) = true)).card := by
  apply count_lb _ _ (fun j => B + 1 + 2*j)
  · intro j hj
    simp only [mem_filter, mem_range, Bool.and_eq_true, Qb, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]; omega
  · intro i j h; omega

lemma sum_alt (g : ℕ → ℕ) (N q : ℕ) (hq : q ≤ 1) (hg : ∀ s, N ≤ g s + (if s % 2 = q then 1 else 0)) :
    ∀ M, M * N ≤ ∑ s ∈ range M, g s + (M + 1 - q) / 2 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, add_mul, one_mul]
    have := hg M
    split_ifs at this <;> omega

lemma card_fin (m n : ℕ) (R : ℕ → ℕ → Bool) :
    ((univ : Finset (Grid m n)).filter (fun x => R x.1.val x.2.val = true)).card =
      ∑ r ∈ range (2*m), ((range (2*n)).filter (fun c => R r c = true)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  have : ∀ i : Fin (2*m), (∑ j : Fin (2*n), if R i.val j.val = true then 1 else 0) =
      ((range (2*n)).filter (fun c => R i.val c = true)).card := fun i => by
    rw [card_filter]; exact Fin.sum_univ_eq_sum_range (fun c => if R i.val c = true then 1 else 0) (2*n)
  simp only [this]
  exact Fin.sum_univ_eq_sum_range (fun r => ((range (2*n)).filter (fun c => R r c = true)).card) (2*m)

lemma card_fin_sw (m n : ℕ) (R : ℕ → ℕ → Bool) :
    ((univ : Finset (Grid m n)).filter (fun x => R x.2.val x.1.val = true)).card =
      ∑ r ∈ range (2*n), ((range (2*m)).filter (fun c => R r c = true)).card := by
  rw [card_filter, Fintype.sum_prod_type_right]
  have : ∀ i : Fin (2*n), (∑ j : Fin (2*m), if R i.val j.val = true then 1 else 0) =
      ((range (2*m)).filter (fun c => R i.val c = true)).card := fun i => by
    rw [card_filter]; exact Fin.sum_univ_eq_sum_range (fun c => if R i.val c = true then 1 else 0) (2*m)
  simp only [this]
  exact Fin.sum_univ_eq_sum_range (fun r => ((range (2*m)).filter (fun c => R r c = true)).card) (2*n)

lemma trim {m n : ℕ} (s : Finset (Grid m n)) (K : ℕ) (h1 : K ≤ countColor s true)
    (h2 : K ≤ countColor s false) : ∃ t ⊆ s, balanced t ∧ t.card = 2*K := by
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h1
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq h2
  have hAp : ∀ x ∈ A, parity x = true := fun x hx => (mem_filter.1 (hA hx)).2
  have hBp : ∀ x ∈ B, parity x = false := fun x hx => (mem_filter.1 (hB hx)).2
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro x ha hb; have := hAp x ha; rw [hBp x hb] at this; exact absurd this (by simp)
  refine ⟨A ∪ B, union_subset (hA.trans (filter_subset _ _)) (hB.trans (filter_subset _ _)), ?_, ?_⟩
  · unfold balanced countColor
    rw [filter_union, filter_union, filter_true_of_mem hAp, filter_true_of_mem hBp,
      filter_false_of_mem (fun x hx => by rw [hBp x hx]; simp),
      filter_false_of_mem (fun x hx => by rw [hAp x hx]; simp), union_empty, empty_union, hAc, hBc]
  · rw [card_union_of_disjoint hd, hAc, hBc]; ring

lemma lbO_black (M N : ℕ) (hN : 0 < N) :
    M*N ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 0 (bO N r) r c && decide (r % 2 = c % 2)) = true)).card + (M+1)/2 := by
  have h1 : ∑ r ∈ range (2*M), bO N r / 2 ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 0 (bO N r) r c && decide (r % 2 = c % 2)) = true)).card :=
    sum_le_sum (fun r _ => rowB0 N (bO N r) r (bO_par N r hN).1 (bO_par N r hN).2)
  rw [pair_sum] at h1
  have h2 := sum_alt (fun s => bO N (2*s) / 2 + bO N (2*s+1) / 2) N (1 - N % 2) (by omega)
    (fun s => by unfold bO; split_ifs <;> omega) M
  omega

lemma lbO_white (M N : ℕ) (hN : 0 < N) :
    M*N ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 0 (bO N r) r c && !decide (r % 2 = c % 2)) = true)).card + (M+1)/2 := by
  have h1 : ∑ r ∈ range (2*M), (N - (bO N r + 1) / 2) ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 0 (bO N r) r c && !decide (r % 2 = c % 2)) = true)).card :=
    sum_le_sum (fun r _ => rowW 0 N (bO N r) r (bO_par N r hN).1 (bO_par N r hN).2)
  rw [pair_sum] at h1
  have h2 := sum_alt (fun s => (N - (bO N (2*s) + 1) / 2) + (N - (bO N (2*s+1) + 1) / 2)) N (N % 2)
    (by omega) (fun s => by unfold bO; split_ifs <;> omega) M
  omega

lemma lbT_black (M N : ℕ) (hN : 0 < N) :
    M*(N-1) ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 1 (bT N r) r c && decide (r % 2 = c % 2)) = true)).card := by
  have h1 : ∑ r ∈ range (2*M), (bT N r / 2 + r % 2 - 1) ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 1 (bT N r) r c && decide (r % 2 = c % 2)) = true)).card :=
    sum_le_sum (fun r _ => rowB1 N (bT N r) r (bT_par N r hN).1 (bT_par N r hN).2)
  rw [pair_sum] at h1
  have h2 : ∑ s ∈ range M, (N - 1) ≤ ∑ s ∈ range M, ((bT N (2*s) / 2 + (2*s) % 2 - 1) +
      (bT N (2*s+1) / 2 + (2*s+1) % 2 - 1)) :=
    sum_le_sum (fun s _ => by unfold bT; split_ifs <;> omega)
  simp only [sum_const, card_range, smul_eq_mul] at h2
  omega

lemma lbT_white (M N : ℕ) (hN : 0 < N) :
    M*(N-1) ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 1 (bT N r) r c && !decide (r % 2 = c % 2)) = true)).card := by
  have h1 : ∑ r ∈ range (2*M), (N - (bT N r + 1) / 2) ≤ ∑ r ∈ range (2*M), ((range (2*N)).filter
      (fun c => (Qb 1 (bT N r) r c && !decide (r % 2 = c % 2)) = true)).card :=
    sum_le_sum (fun r _ => rowW 1 N (bT N r) r (bT_par N r hN).1 (bT_par N r hN).2)
  rw [pair_sum] at h1
  have h2 : ∑ s ∈ range M, (N - 1) ≤ ∑ s ∈ range M, ((N - (bT N (2*s) + 1) / 2) +
      (N - (bT N (2*s+1) + 1) / 2)) :=
    sum_le_sum (fun s _ => by unfold bT; split_ifs <;> omega)
  simp only [sum_const, card_range, smul_eq_mul] at h2
  omega

lemma lb_open (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    2*(min m n*(max m n-1)+min m n/2) ∈ attainable m n := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h]
    set S := (univ : Finset (Grid m n)).filter
      (fun x => Qb 0 (bO n x.1.val) x.1.val x.2.val = true) with hS
    have hind : independent S := by
      intro x hx y hy hadj; rw [hS, mem_filter] at hx hy
      exact Q_open_ind n _ _ _ _ hx.2 hy.2 hadj
    have hB : countColor S true = ∑ r ∈ range (2*m), ((range (2*n)).filter
        (fun c => (Qb 0 (bO n r) r c && decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin m n (fun r c => Qb 0 (bO n r) r c && decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp [parity]
    have hW : countColor S false = ∑ r ∈ range (2*m), ((range (2*n)).filter
        (fun c => (Qb 0 (bO n r) r c && !decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin m n (fun r c => Qb 0 (bO n r) r c && !decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp [parity]
    have l1 := lbO_black m n hn
    have l2 := lbO_white m n hn
    have e : m * (n-1) = m*n - m := Nat.mul_sub_one m n
    have h3 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
    obtain ⟨t, hts, hbt, hct⟩ := trim S (m*(n-1) + m/2) (by omega) (by omega)
    exact ⟨t, fun x hx y hy => hind x (hts hx) y (hts hy), hbt, hct⟩
  · rw [min_eq_right h, max_eq_left h]
    set S := (univ : Finset (Grid m n)).filter
      (fun x => Qb 0 (bO m x.2.val) x.2.val x.1.val = true) with hS
    have hind : independent S := by
      intro x hx y hy hadj; rw [hS, mem_filter] at hx hy
      unfold adjacent at hadj
      exact Q_open_ind m _ _ _ _ hx.2 hy.2 (by omega)
    have hB : countColor S true = ∑ r ∈ range (2*n), ((range (2*m)).filter
        (fun c => (Qb 0 (bO m r) r c && decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin_sw m n (fun r c => Qb 0 (bO m r) r c && decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp only [parity, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    have hW : countColor S false = ∑ r ∈ range (2*n), ((range (2*m)).filter
        (fun c => (Qb 0 (bO m r) r c && !decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin_sw m n (fun r c => Qb 0 (bO m r) r c && !decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp only [parity, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    have l1 := lbO_black n m hm
    have l2 := lbO_white n m hm
    have e : n * (m-1) = n*m - n := Nat.mul_sub_one n m
    have h3 : n ≤ n * m := Nat.le_mul_of_pos_right n hm
    obtain ⟨t, hts, hbt, hct⟩ := trim S (n*(m-1) + n/2) (by omega) (by omega)
    exact ⟨t, fun x hx y hy => hind x (hts hx) y (hts hy), hbt, hct⟩

lemma lb_tor (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    2*min m n*(max m n-1) ∈ torAttainable m n := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h, mul_assoc]
    set S := (univ : Finset (Grid m n)).filter
      (fun x => Qb 1 (bT n x.1.val) x.1.val x.2.val = true) with hS
    have hind : torIndependent S := by
      intro p hp; rw [hS, mem_filter] at hp
      constructor <;> intro hq <;> rw [hS, mem_filter] at hq
      · exact Q_tor_ind m n _ _ _ _ hm p.1.2 p.2.2 hp.2 hq.2 (Or.inl ⟨next_val _, rfl⟩)
      · exact Q_tor_ind m n _ _ _ _ hm p.1.2 p.2.2 hp.2 hq.2 (Or.inr ⟨rfl, next_val _⟩)
    have hB : countColor S true = ∑ r ∈ range (2*m), ((range (2*n)).filter
        (fun c => (Qb 1 (bT n r) r c && decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin m n (fun r c => Qb 1 (bT n r) r c && decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp [parity]
    have hW : countColor S false = ∑ r ∈ range (2*m), ((range (2*n)).filter
        (fun c => (Qb 1 (bT n r) r c && !decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin m n (fun r c => Qb 1 (bT n r) r c && !decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp [parity]
    have l1 := lbT_black m n hn
    have l2 := lbT_white m n hn
    obtain ⟨t, hts, hbt, hct⟩ := trim S (m*(n-1)) (by omega) (by omega)
    refine ⟨t, fun p hp => ⟨fun hq => (hind p (hts hp)).1 (hts hq),
      fun hq => (hind p (hts hp)).2 (hts hq)⟩, hbt, hct⟩
  · rw [min_eq_right h, max_eq_left h, mul_assoc]
    set S := (univ : Finset (Grid m n)).filter
      (fun x => Qb 1 (bT m x.2.val) x.2.val x.1.val = true) with hS
    have hind : torIndependent S := by
      intro p hp; rw [hS, mem_filter] at hp
      constructor <;> intro hq <;> rw [hS, mem_filter] at hq
      · exact Q_tor_ind n m _ _ _ _ hn p.2.2 p.1.2 hp.2 hq.2 (Or.inr ⟨rfl, next_val _⟩)
      · exact Q_tor_ind n m _ _ _ _ hn p.2.2 p.1.2 hp.2 hq.2 (Or.inl ⟨next_val _, rfl⟩)
    have hB : countColor S true = ∑ r ∈ range (2*n), ((range (2*m)).filter
        (fun c => (Qb 1 (bT m r) r c && decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin_sw m n (fun r c => Qb 1 (bT m r) r c && decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp only [parity, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    have hW : countColor S false = ∑ r ∈ range (2*n), ((range (2*m)).filter
        (fun c => (Qb 1 (bT m r) r c && !decide (r % 2 = c % 2)) = true)).card := by
      unfold countColor; rw [hS, filter_filter,
        ← card_fin_sw m n (fun r c => Qb 1 (bT m r) r c && !decide (r % 2 = c % 2))]
      congr 1; apply filter_congr; intro x _; simp only [parity, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    have l1 := lbT_black n m hm
    have l2 := lbT_white n m hm
    obtain ⟨t, hts, hbt, hct⟩ := trim S (n*(m-1)) (by omega) (by omega)
    refine ⟨t, fun p hp => ⟨fun hq => (hind p (hts hp)).1 (hts hq),
      fun hq => (hind p (hts hp)).2 (hts hq)⟩, hbt, hct⟩

end OMA.S_mo_141686
theorem OMA.solution : type_of% @OMA.S_mo_141686.main := by
  intro m n hm hn
  refine ⟨⟨OMA.S_mo_141686.lb_open m n hm hn, ?_⟩, ⟨OMA.S_mo_141686.lb_tor m n hm hn, ?_⟩⟩
  · rintro k ⟨s, hi, hb, rfl⟩
    exact OMA.S_mo_141686.ub_main_open m n hm hn s hi hb
  · rintro k ⟨s, hi, hb, rfl⟩
    exact OMA.S_mo_141686.ub_main_tor m n hm hn s hi hb

