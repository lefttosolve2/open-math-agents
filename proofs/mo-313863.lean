import OMAStatements.S_mo_313863
import Mathlib

-- Problem: mo-313863
-- Upstream: https://mathoverflow.net/questions/313863
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_313863

namespace OMA.Aux313863

def pe {n N : ℕ} (f : Fin (n+1) → Fin N) : Finset (Edge n N) :=
  Finset.univ.image (fun j : Fin n => (j, f j.castSucc, f j.succ))

noncomputable def ind {n N : ℕ} (S : Finset (Edge n N)) (ω : Edge n N → Bool) : ℝ :=
  if ∀ e ∈ S, ω e = true then 1 else 0

def P (n N : ℕ) (x y : Fin N) : Finset (Fin (n+1) → Fin N) :=
  Finset.univ.filter (fun f => f 0 = x ∧ f (Fin.last n) = y)

def agr {n N : ℕ} (f g : Fin (n+1) → Fin N) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => f i = g i)

def sh {n : ℕ} (B : Finset (Fin (n+1))) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => j.castSucc ∈ B ∧ j.succ ∈ B)).card

noncomputable def Z (n N : ℕ) (x y : Fin N) (ω : Edge n N → Bool) : ℝ :=
  ∑ f ∈ P n N x y, ind (pe f) ω

lemma weight_nonneg {n N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ω : Edge n N → Bool) :
    0 ≤ weight p ω := by
  unfold weight
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> linarith

lemma ind_nonneg {n N : ℕ} (S : Finset (Edge n N)) (ω : Edge n N → Bool) : 0 ≤ ind S ω := by
  unfold ind; split_ifs <;> norm_num

lemma ind_union {n N : ℕ} (S T : Finset (Edge n N)) (ω : Edge n N → Bool) :
    ind (S ∪ T) ω = ind S ω * ind T ω := by
  unfold ind
  by_cases hS : ∀ e ∈ S, ω e = true
  · by_cases hT : ∀ e ∈ T, ω e = true
    · rw [if_pos hS, if_pos hT, if_pos (Finset.forall_mem_union.mpr ⟨hS, hT⟩)]; norm_num
    · rw [if_neg hT, if_neg (fun h => hT (Finset.forall_mem_union.mp h).2)]; norm_num
  · rw [if_neg hS, if_neg (fun h => hS (Finset.forall_mem_union.mp h).1)]; norm_num

lemma sum_weight_ind {n N : ℕ} (p : ℝ) (S : Finset (Edge n N)) :
    ∑ ω : Edge n N → Bool, weight p ω * ind S ω = p ^ S.card := by
  obtain ⟨G, hG⟩ : ∃ G : Edge n N → Bool → ℝ, G = fun e b =>
      if e ∈ S then (if b = true then p else 0) else (if b = true then p else 1 - p) := ⟨_, rfl⟩
  have h : ∀ ω : Edge n N → Bool, weight p ω * ind S ω = ∏ e, G e (ω e) := by
    intro ω
    unfold weight ind
    rw [hG]
    split_ifs with h
    · rw [mul_one]; apply Finset.prod_congr rfl; intro e _
      by_cases he : e ∈ S
      · simp [he, h e he]
      · simp only [if_neg he]
    · rw [mul_zero]; push Not at h; obtain ⟨e, he, hω⟩ := h
      symm; apply Finset.prod_eq_zero (Finset.mem_univ e); simp [he, hω]
  rw [Finset.sum_congr rfl (fun ω _ => h ω)]
  have hps := Finset.prod_univ_sum (fun _ : Edge n N => (Finset.univ : Finset Bool)) G
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  have h2 : ∀ e : Edge n N, (∑ b : Bool, G e b) = if e ∈ S then p else 1 := by
    intro e
    rw [hG]
    by_cases he : e ∈ S <;> simp [he]
  rw [Finset.prod_congr rfl (fun e _ => h2 e), Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  congr 2
  ext e; simp

lemma card_pe {n N : ℕ} (f : Fin (n+1) → Fin N) : (pe f).card = n := by
  unfold pe
  rw [Finset.card_image_of_injective]
  · simp
  · intro j j' h
    have := congrArg Prod.fst h
    simpa using this

lemma card_agree {n N : ℕ} (S : Finset (Fin (n+1))) (h : Fin (n+1) → Fin N) :
    (Finset.univ.filter (fun g : Fin (n+1) → Fin N => ∀ i ∈ S, g i = h i)).card
      = N ^ (n + 1 - S.card) := by
  have e1 : Finset.univ.filter (fun g : Fin (n+1) → Fin N => ∀ i ∈ S, g i = h i) =
      Fintype.piFinset (fun i => if i ∈ S then ({h i} : Finset (Fin N)) else Finset.univ) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hg i
      by_cases hi : i ∈ S
      · simp [hi, hg i hi]
      · simp [hi]
    · intro hg i hi
      have := hg i
      simpa [hi] using this
  rw [e1, Fintype.card_piFinset]
  have e2 : ∀ i : Fin (n+1), (if i ∈ S then ({h i} : Finset (Fin N)) else Finset.univ).card
      = if i ∈ S then 1 else N := by
    intro i; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun i _ => e2 i), Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  congr 1
  have e3 : Finset.univ.filter (fun i : Fin (n+1) => i ∉ S) = Sᶜ := by ext; simp
  rw [e3, Finset.card_compl, Fintype.card_fin]

lemma zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n+1)) ≠ Fin.last n := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma card_P {n N : ℕ} (hn : 1 ≤ n) (x y : Fin N) : (P n N x y).card = N ^ (n - 1) := by
  have h0l := zero_ne_last hn
  have e : P n N x y = Finset.univ.filter (fun g : Fin (n+1) → Fin N =>
      ∀ i ∈ ({0, Fin.last n} : Finset (Fin (n+1))),
        g i = (fun i => if i = 0 then x else y) i) := by
    unfold P; ext g; simp [h0l.symm]
  rw [e, card_agree, Finset.card_pair h0l]
  have : n + 1 - 2 = n - 1 := by omega
  rw [this]

lemma sum_weight_Z {n N : ℕ} (hn : 1 ≤ n) (p : ℝ) (x y : Fin N) :
    ∑ ω, weight p ω * Z n N x y ω = (N:ℝ)^(n-1) * p^n := by
  unfold Z
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_weight_ind, card_pe]
  rw [Finset.sum_const, card_P hn]; simp

lemma conn_iff {n N : ℕ} (x y : Fin N) (ω : Edge n N → Bool) :
    Connected n N x y ω ↔ ∃ f ∈ P n N x y, ∀ e ∈ pe f, ω e = true := by
  unfold Connected P pe
  constructor
  · rintro ⟨f, h0, hl, h⟩
    refine ⟨f, by simp [h0, hl], ?_⟩
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨j, -, rfl⟩ := he
    exact h j
  · rintro ⟨f, hf, h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨f, hf.1, hf.2, fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

lemma Z_nonneg {n N : ℕ} (x y : Fin N) (ω : Edge n N → Bool) : 0 ≤ Z n N x y ω :=
  Finset.sum_nonneg (fun _ _ => ind_nonneg _ _)

lemma one_le_Z {n N : ℕ} {x y : Fin N} {ω : Edge n N → Bool} (h : Connected n N x y ω) :
    1 ≤ Z n N x y ω := by
  obtain ⟨f, hf, h⟩ := (conn_iff x y ω).mp h
  have : ind (pe f) ω = 1 := by unfold ind; rw [if_pos h]
  rw [← this]
  exact Finset.single_le_sum (f := fun f => ind (pe f) ω) (fun g _ => ind_nonneg _ _) hf

lemma Z_eq_zero {n N : ℕ} {x y : Fin N} {ω : Edge n N → Bool} (h : ¬ Connected n N x y ω) :
    Z n N x y ω = 0 := by
  apply Finset.sum_eq_zero
  intro f hf
  unfold ind
  rw [if_neg]
  intro h'
  exact h ((conn_iff x y ω).mpr ⟨f, hf, h'⟩)

lemma connProb_le {n N : ℕ} {p : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x y : Fin N) :
    connProb n N p x y ≤ (N:ℝ)^(n-1) * p^n := by
  rw [← sum_weight_Z hn p x y]
  unfold connProb
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with hc
  · have := one_le_Z hc
    nlinarith [weight_nonneg h0 h1 ω]
  · exact mul_nonneg (weight_nonneg h0 h1 ω) (Z_nonneg _ _ _)

lemma p0_pow {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) : p0 n N ^ n * (N:ℝ)^(n-1) = 1 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  unfold p0
  have e1 : ((N:ℝ) ^ (-(((n : ℝ) - 1) / n))) ^ n = (N:ℝ) ^ (-(((n : ℝ) - 1) / n) * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have e2 : (N:ℝ)^(n-1) = (N:ℝ)^(((n-1:ℕ):ℝ)) := (Real.rpow_natCast _ _).symm
  have e3 : (-(((n:ℝ) - 1) / n) * n + ((n - 1 : ℕ) : ℝ)) = 0 := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn]; field_simp; simp
  rw [e1, e2, ← Real.rpow_add hNpos, e3, Real.rpow_zero]

lemma sh_le {n : ℕ} (B : Finset (Fin (n+1))) (h0 : (0:Fin (n+1)) ∈ B) (hl : Fin.last n ∈ B)
    (m : Fin (n+1)) (hm : m ∉ B) : sh B + 2 ≤ B.card := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ h0)
  have hml : m ≠ Fin.last n := fun h => hm (h ▸ hl)
  have h0l : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro h
    have h1 := congrArg Fin.val h
    have h2 : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
    have h3 := m.isLt
    simp at h1
    omega
  have hc : ((B.erase 0).erase (Fin.last n)).card + 2 = B.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0l.symm, hl⟩),
      Finset.card_erase_of_mem h0]
    have : 2 ≤ B.card := by
      rw [← Finset.card_pair h0l]
      apply Finset.card_le_card
      intro i hi
      simp at hi
      rcases hi with rfl | rfl <;> assumption
    omega
  rw [← hc]
  apply Nat.add_le_add_right
  unfold sh
  apply Finset.card_le_card_of_injOn (fun j : Fin n => if j.succ < m then j.succ else j.castSucc)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    split_ifs with hlt
    · refine ⟨⟨hj.2, ?_⟩, ?_⟩
      · exact Fin.succ_ne_zero j
      · intro h
        rw [h] at hlt
        exact absurd hlt (Fin.not_lt.mpr (Fin.le_last m))
    · refine ⟨⟨hj.1, ?_⟩, ?_⟩
      swap
      · exact (Fin.castSucc_lt_last j).ne
      · intro h
        have hjm : j.succ ≠ m := fun h' => hm (h' ▸ hj.2)
        have h1 := congrArg Fin.val h
        have h2 : (j.succ).val ≠ m.val := fun h' => hjm (Fin.ext h')
        have h3 : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
        simp [Fin.lt_def] at hlt h1 h2
        omega
  · intro j hj j' hj' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    have a1 : (j.castSucc).val ≠ m.val := fun h' => hm ((Fin.ext h') ▸ hj.1)
    have a2 : (j'.castSucc).val ≠ m.val := fun h' => hm ((Fin.ext h') ▸ hj'.1)
    have a3 : (j.succ).val ≠ m.val := fun h' => hm ((Fin.ext h') ▸ hj.2)
    have a4 : (j'.succ).val ≠ m.val := fun h' => hm ((Fin.ext h') ▸ hj'.2)
    simp only at heq
    apply Fin.ext
    split_ifs at heq with c1 c2 c2 <;>
      · have h1 := congrArg Fin.val heq
        simp [Fin.lt_def] at c1 c2 h1 a1 a2 a3 a4
        omega

lemma card_union_ge {n N : ℕ} (f g : Fin (n+1) → Fin N) :
    2 * n ≤ (pe f ∪ pe g).card + sh (agr f g) := by
  have h1 := Finset.card_union_add_card_inter (pe f) (pe g)
  rw [card_pe, card_pe] at h1
  have h2 : (pe f ∩ pe g).card ≤ sh (agr f g) := by
    unfold sh
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
      (f := fun j : Fin n => (j, f j.castSucc, f j.succ)))
    intro e he
    rw [Finset.mem_inter] at he
    obtain ⟨hf, hg⟩ := he
    unfold pe at hf hg
    rw [Finset.mem_image] at hf hg
    obtain ⟨j, -, rfl⟩ := hf
    obtain ⟨j', -, h⟩ := hg
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, ha, hb⟩ := h
    rw [Finset.mem_image]
    refine ⟨j', ?_, rfl⟩
    simp [agr, ha, hb]
  omega

lemma term_bound {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {p K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (h1 : K ≤ p * N) (h2 : K ≤ p^n * (N:ℝ)^(n-1)) (B : Finset (Fin (n+1)))
    (h0 : 0 ∈ B) (hl : Fin.last n ∈ B) :
    (N:ℝ)^(n+1-B.card) * p^(2*n - sh B)
      ≤ p^(2*n) * (N:ℝ)^(n-1) * (if B = {0, Fin.last n} then 1 else 1/K) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hKpos : 0 < K := by linarith
  have h0l := zero_ne_last (show 1 ≤ n by omega)
  by_cases hB : B = Finset.univ
  · have hsh : sh B ≤ n := by
      unfold sh; exact (Finset.card_le_univ _).trans (by simp)
    have hne : B ≠ {0, Fin.last n} := by
      intro h
      have h3 := congrArg Finset.card h
      rw [hB, Finset.card_univ, Fintype.card_fin, Finset.card_pair h0l] at h3
      omega
    rw [if_neg hne]
    have hc : B.card = n + 1 := by rw [hB, Finset.card_univ, Fintype.card_fin]
    rw [hc, Nat.sub_self, pow_zero, one_mul]
    have a1 : p^(2*n - sh B) ≤ p^n := pow_le_pow_of_le_one hp0.le hp1 (by omega)
    have a2 : p^n * K ≤ p^n * (p^n * (N:ℝ)^(n-1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [mul_one_div, le_div_iff₀ hKpos]
    calc p^(2*n - sh B) * K ≤ p^n * K := mul_le_mul_of_nonneg_right a1 hKpos.le
      _ ≤ p^n * (p^n * (N:ℝ)^(n-1)) := a2
      _ = p^(2*n) * (N:ℝ)^(n-1) := by ring
  · obtain ⟨m, hm⟩ : ∃ m, m ∉ B := by
      by_contra hcon
      push Not at hcon
      exact hB (Finset.eq_univ_iff_forall.mpr hcon)
    have hs := sh_le B h0 hl m hm
    have hlt : B.card < n + 1 := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hB)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    obtain ⟨t, ht⟩ : ∃ t, B.card = t + 2 := ⟨B.card - 2, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, n = a + t + 1 := ⟨n - t - 1, by omega⟩
    have hpN : 1 ≤ p * N := le_trans hK h1
    have key : ∀ φ : ℝ, 0 ≤ φ → 1 ≤ (p * N)^t * φ →
        (N:ℝ)^(n+1-B.card) * p^(2*n - sh B) ≤ p^(2*n) * (N:ℝ)^(n-1) * φ := by
      intro φ hφ hφ1
      have e1 : n + 1 - B.card = a := by omega
      have e2 : n - 1 = a + t := by omega
      have e3 : 2 * n = (2*a+t+2) + t := by omega
      have a1 : p^(2*n - sh B) ≤ p^(2*a+t+2) := pow_le_pow_of_le_one hp0.le hp1 (by omega)
      rw [e1, e2, e3]
      rw [← e3]
      calc (N:ℝ)^a * p^(2*n - sh B) ≤ (N:ℝ)^a * p^(2*a+t+2) :=
            mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = (N:ℝ)^a * p^(2*a+t+2) * 1 := by ring
        _ ≤ (N:ℝ)^a * p^(2*a+t+2) * ((p * N)^t * φ) :=
            mul_le_mul_of_nonneg_left hφ1 (by positivity)
        _ = p^(2*a+t+2+t) * (N:ℝ)^(a+t) * φ := by ring
        _ = p^(2*n) * (N:ℝ)^(a+t) * φ := by rw [← e3]
    split_ifs with hpair
    · apply key 1 zero_le_one
      rw [mul_one]
      exact one_le_pow₀ hpN
    · apply key (1/K) (by positivity)
      have ht1 : 1 ≤ t := by
        by_contra hcon
        apply hpair
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          simp at hi
          rcases hi with rfl | rfl <;> assumption
        · rw [Finset.card_pair h0l]; omega
      rw [mul_one_div, le_div_iff₀ hKpos, one_mul]
      exact le_trans h1 (le_self_pow₀ hpN (by omega))

lemma second_moment {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {p K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (h1 : K ≤ p * N) (h2 : K ≤ p^n * (N:ℝ)^(n-1)) (x y : Fin N) :
    ∑ ω, weight p ω * Z n N x y ω ^ 2 ≤ ((N:ℝ)^(n-1) * p^n)^2 * (1 + 2^(n+1)/K) := by
  have hKpos : 0 < K := by linarith
  have hpair : ∀ f ∈ P n N x y, ∀ g ∈ P n N x y,
      ∑ ω, weight p ω * (ind (pe f) ω * ind (pe g) ω) ≤ p^(2*n - sh (agr f g)) := by
    intro f _ g _
    simp_rw [← ind_union]
    rw [sum_weight_ind]
    exact pow_le_pow_of_le_one hp0.le hp1 (by have := card_union_ge f g; omega)
  have hexp : ∑ ω, weight p ω * Z n N x y ω ^ 2 = ∑ f ∈ P n N x y, ∑ g ∈ P n N x y,
      ∑ ω, weight p ω * (ind (pe f) ω * ind (pe g) ω) := by
    unfold Z
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_comm]
  have hinner : ∀ f ∈ P n N x y, ∑ g ∈ P n N x y, p^(2*n - sh (agr f g))
      ≤ p^(2*n) * (N:ℝ)^(n-1) * (1 + 2^(n+1)/K) := by
    intro f hf
    obtain ⟨BB, hBB⟩ : ∃ BB : Finset (Finset (Fin (n+1))),
      BB = Finset.univ.filter (fun B => 0 ∈ B ∧ Fin.last n ∈ B) := ⟨_, rfl⟩
    have hmaps : ∀ g ∈ P n N x y, agr f g ∈ BB := by
      intro g hg
      simp only [hBB, agr, P, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg ⊢
      exact ⟨hf.1.trans hg.1.symm, hf.2.trans hg.2.symm⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ B ∈ BB, ∑ g ∈ (P n N x y).filter (fun g => agr f g = B), p^(2*n - sh (agr f g))
        ≤ ∑ B ∈ BB, (N:ℝ)^(n+1-B.card) * p^(2*n - sh B) := by
          apply Finset.sum_le_sum; intro B hB
          rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2])]
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← Nat.cast_pow, ← card_agree B f]
          refine Nat.cast_le.mpr (Finset.card_le_card ?_)
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          intro i hi
          rw [← hg.2] at hi
          simp only [agr, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi.symm
      _ ≤ ∑ B ∈ BB, p^(2*n) * (N:ℝ)^(n-1) * (if B = {0, Fin.last n} then 1 else 1/K) := by
          apply Finset.sum_le_sum; intro B hB
          simp only [hBB, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          exact term_bound hn hN hp0 hp1 hK h1 h2 B hB.1 hB.2
      _ ≤ p^(2*n) * (N:ℝ)^(n-1) * (1 + 2^(n+1)/K) := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ B ∈ BB, (if B = {0, Fin.last n} then (1:ℝ) else 1/K)
              ≤ ∑ B ∈ BB, ((if B = {0, Fin.last n} then (1:ℝ) else 0) + 1/K) := by
                apply Finset.sum_le_sum; intro B _
                have : 0 ≤ 1 / K := by positivity
                split_ifs <;> linarith
            _ ≤ 1 + 2^(n+1)/K := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                apply add_le_add
                · rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
                · have hc : (BB.card : ℝ) ≤ 2^(n+1) := by
                    have : BB.card ≤ 2^(n+1) := by
                      rw [hBB]
                      refine (Finset.card_filter_le _ _).trans ?_
                      simp
                    exact_mod_cast this
                  rw [mul_one_div]
                  exact div_le_div_of_nonneg_right hc hKpos.le
  rw [hexp]
  calc ∑ f ∈ P n N x y, ∑ g ∈ P n N x y, ∑ ω, weight p ω * (ind (pe f) ω * ind (pe g) ω)
      ≤ ∑ f ∈ P n N x y, p^(2*n) * (N:ℝ)^(n-1) * (1 + 2^(n+1)/K) := by
        apply Finset.sum_le_sum; intro f hf
        exact (Finset.sum_le_sum (fun g hg => hpair f hf g hg)).trans (hinner f hf)
    _ = ((N:ℝ)^(n-1) * p^n)^2 * (1 + 2^(n+1)/K) := by
        rw [Finset.sum_const, card_P (by omega), nsmul_eq_mul, Nat.cast_pow]; ring

lemma connProb_nonneg {n N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x y : Fin N) :
    0 ≤ connProb n N p x y := by
  unfold connProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact weight_nonneg h0 h1 ω
  · exact le_refl _

lemma connProb_ge {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {p K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (h1 : K ≤ p * N) (h2 : K ≤ p^n * (N:ℝ)^(n-1)) (x y : Fin N) :
    1 - 2^(n+1)/K ≤ connProb n N p x y := by
  have hKpos : 0 < K := by linarith
  have hμ : 0 < (N:ℝ)^(n-1) * p^n := by
    have : (0:ℝ) < N := by exact_mod_cast hN
    positivity
  have cs : (∑ ω, weight p ω * Z n N x y ω)^2
      ≤ connProb n N p x y * ∑ ω, weight p ω * Z n N x y ω ^ 2 := by
    unfold connProb
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro ω _
      split_ifs
      · exact weight_nonneg hp0.le hp1 ω
      · exact le_refl _
    · intro ω _
      exact mul_nonneg (weight_nonneg hp0.le hp1 ω) (sq_nonneg _)
    · intro ω _
      split_ifs with hc
      · exact le_of_eq (by ring)
      · rw [Z_eq_zero hc]; exact le_of_eq (by ring)
  rw [sum_weight_Z (by omega)] at cs
  have sm := second_moment hn hN hp0 hp1 hK h1 h2 x y
  have hc0 := connProb_nonneg (n := n) hp0.le hp1 x y
  have h3 : ((N:ℝ)^(n-1) * p^n)^2 * 1 ≤
      ((N:ℝ)^(n-1) * p^n)^2 * (connProb n N p x y * (1 + 2^(n+1)/K)) := by
    have := cs.trans (mul_le_mul_of_nonneg_left sm hc0)
    linarith
  have h4 : 1 ≤ connProb n N p x y * (1 + 2^(n+1)/K) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have hδ : 0 ≤ (2:ℝ)^(n+1)/K := by positivity
  by_contra hcon
  push Not at hcon
  nlinarith

end OMA.Aux313863

open OMA.Aux313863 in
theorem OMA.solution : type_of% @OMA.S_mo_313863.main := by
  constructor
  · intro n N p hn h0 h1 x y
    have hN : 1 ≤ N := by have := x.isLt; omega
    have hNpos : (0:ℝ) < (N:ℝ)^(n-1) := by
      have : (0:ℝ) < N := by exact_mod_cast hN
      positivity
    have hp := p0_pow hn hN
    have e : p0 n N ^ n = ((N:ℝ)^(n-1))⁻¹ := eq_inv_of_mul_eq_one_left hp
    rw [div_pow, e, div_inv_eq_mul, mul_comm]
    exact connProb_le hn h0 h1 x y
  · intro n hn ε hε
    refine ⟨2^(n+1)/ε + 1, ?_⟩
    intro N p hp1 hKp x y
    have hN : 1 ≤ N := by have := x.isLt; omega
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0:ℝ) < N := by linarith
    have hK : (1:ℝ) ≤ 2^(n+1)/ε + 1 := by
      have : (0:ℝ) ≤ 2^(n+1)/ε := by positivity
      linarith
    have hKpos : (0:ℝ) < 2^(n+1)/ε + 1 := by linarith
    have hp0pos : 0 < p0 n N := by unfold p0; exact Real.rpow_pos_of_pos hNpos _
    have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hKpos hp0pos) hKp
    have hpw := p0_pow (show 1 ≤ n by omega) hN
    have hp0ge : (N:ℝ)⁻¹ ≤ p0 n N := by
      unfold p0
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hNr
      have hn' : (0:ℝ) < n := by positivity
      rw [neg_le_neg_iff, div_le_one hn']
      linarith
    have h1 : 2^(n+1)/ε + 1 ≤ p * N := by
      have a : (2^(n+1)/ε + 1) * (N:ℝ)⁻¹ ≤ p :=
        le_trans (mul_le_mul_of_nonneg_left hp0ge hKpos.le) hKp
      have b := mul_le_mul_of_nonneg_right a hNpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one] at b
    have h2 : 2^(n+1)/ε + 1 ≤ p^n * (N:ℝ)^(n-1) := by
      have a : ((2^(n+1)/ε + 1) * p0 n N)^n ≤ p^n :=
        pow_le_pow_left₀ (by positivity) hKp n
      have b : (2^(n+1)/ε + 1 : ℝ) ≤ (2^(n+1)/ε + 1)^n := le_self_pow₀ hK (by omega)
      calc (2^(n+1)/ε + 1 : ℝ) ≤ (2^(n+1)/ε + 1)^n := b
        _ = ((2^(n+1)/ε + 1) * p0 n N)^n * (N:ℝ)^(n-1) := by
            rw [mul_pow, mul_assoc, hpw, mul_one]
        _ ≤ p^n * (N:ℝ)^(n-1) := mul_le_mul_of_nonneg_right a (by positivity)
    have key := connProb_ge hn hN hp0 hp1 hK h1 h2 x y
    have hle : (2:ℝ)^(n+1)/(2^(n+1)/ε + 1) ≤ ε := by
      rw [div_le_iff₀ hKpos]
      have : ε * (2^(n+1)/ε + 1) = 2^(n+1) + ε := by field_simp
      rw [this]; linarith
    linarith
