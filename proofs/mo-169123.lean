import OMAStatements.S_mo_169123
import Mathlib

namespace OMA.MO169123
open OMA.S_mo_169123 Finset

variable {n d q : ℕ}

def graphOf (g : Fin n × Fin d → Fin q) : Finset (Fin n × Fin (d * q)) :=
  univ.image (fun p : Fin n × Fin d => (p.1, finProdFinEquiv (p.2, g p)))

lemma nbhd_graphOf (g : Fin n × Fin d → Fin q) (S : Finset (Fin n)) :
    nbhd (graphOf g) S = (S ×ˢ (univ : Finset (Fin d))).image
      (fun p => finProdFinEquiv (p.2, g p)) := by
  ext x
  simp only [nbhd, graphOf, mem_image, mem_filter, mem_univ, true_and, mem_product, and_true]
  constructor
  · rintro ⟨e, ⟨⟨p, rfl⟩, hS⟩, rfl⟩
    exact ⟨p, hS, rfl⟩
  · rintro ⟨p, hS, rfl⟩
    exact ⟨_, ⟨⟨p, rfl⟩, hS⟩, rfl⟩

lemma regular_graphOf (g : Fin n × Fin d → Fin q) : IsLeftRegular (graphOf g) d := by
  intro j
  rw [nbhd_graphOf, card_image_of_injOn]
  · simp
  · rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
    simp only [coe_product, coe_singleton, coe_univ, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true] at ha ha'
    have := finProdFinEquiv.injective h
    simp only [Prod.mk.injEq] at this
    simp [ha, ha', this.1]

/-- collision positions -/
def Q (S : Finset (Fin n)) (g : Fin n × Fin d → Fin q) : Finset (Fin n × Fin d) :=
  (S ×ˢ univ).filter (fun p => ∃ j ∈ S, j < p.1 ∧ g (j, p.2) = g p)

lemma card_le_nbhd_add_Q (g : Fin n × Fin d → Fin q) (S : Finset (Fin n)) :
    S.card * d ≤ (nbhd (graphOf g) S).card + (Q S g).card := by
  have hsub : Q S g ⊆ S ×ˢ univ := filter_subset _ _
  have h1 := card_sdiff_add_card_eq_card hsub
  rw [card_product, card_univ, Fintype.card_fin] at h1
  have h2 : ((S ×ˢ univ) \ Q S g).card ≤ (nbhd (graphOf g) S).card := by
    rw [nbhd_graphOf]
    apply card_le_card_of_injOn (fun p => finProdFinEquiv (p.2, g p))
    · intro p hp
      have hp' := (mem_sdiff.1 hp).1
      exact mem_image_of_mem _ hp'
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
      have := finProdFinEquiv.injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨hb, hg⟩ := this
      subst hb
      simp only [coe_sdiff, coe_product, coe_univ, Set.mem_diff, Set.mem_prod, Set.mem_univ,
        and_true, mem_coe, Q, mem_filter, mem_product, mem_univ, not_and, not_exists] at hp hp'
      rcases lt_trichotomy a a' with hlt | heq | hgt
      · exact absurd hg (hp'.2 hp'.1 a hp.1 hlt)
      · rw [heq]
      · exact absurd hg.symm (hp.2 hp.1 a' hp'.1 hgt)
  omega

def Ev (P : Finset (Fin n × Fin d)) (π : (a : Fin n × Fin d) → a ∈ P → Fin n) :
    Finset (Fin n × Fin d → Fin q) :=
  univ.filter (fun g => ∀ a (h : a ∈ P), π a h < a.1 ∧ g (π a h, a.2) = g a)

lemma card_Ev (P : Finset (Fin n × Fin d)) (π : (a : Fin n × Fin d) → a ∈ P → Fin n) :
    (Ev (q := q) P π).card ≤ q ^ (n * d - P.card) := by
  have hc : Fintype.card ({x // x ∉ P} → Fin q) = q ^ (n * d - P.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  rw [← hc, ← card_univ]
  apply card_le_card_of_injOn (fun g x => g x.1)
  · intro g _; exact mem_univ _
  · intro g hg g' hg' heq
    simp only [Ev, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg hg'
    have key : ∀ (N : ℕ) (a : Fin n × Fin d), a.1.val < N → g a = g' a := by
      intro N
      induction N with
      | zero => intro a ha; exact absurd ha (Nat.not_lt_zero _)
      | succ N ih =>
        intro a ha
        by_cases hP : a ∈ P
        · obtain ⟨h1, h2⟩ := hg a hP
          obtain ⟨_, h2'⟩ := hg' a hP
          rw [← h2, ← h2']
          apply ih
          have : (π a hP).val < a.1.val := h1
          simp only
          omega
        · exact congrFun heq ⟨a, hP⟩
    funext a
    exact key _ a (Nat.lt_succ_self _)


def U (S : Finset (Fin n)) (t : ℕ) : Finset (Fin n × Fin d → Fin q) :=
  (powersetCard t (S ×ˢ (univ : Finset (Fin d)))).biUnion
    (fun P => (P.pi (fun _ => S)).biUnion (fun π => Ev P π))

lemma mem_U (S : Finset (Fin n)) (t : ℕ) (g : Fin n × Fin d → Fin q) (h : t ≤ (Q S g).card) :
    g ∈ U S t := by
  obtain ⟨P, hPQ, hPc⟩ := exists_subset_card_eq h
  have hmem : ∀ a ∈ P, ∃ j ∈ S, j < a.1 ∧ g (j, a.2) = g a := by
    intro a ha
    have := hPQ ha
    simp only [Q, mem_filter] at this
    exact this.2
  let π : (a : Fin n × Fin d) → a ∈ P → Fin n := fun a ha => Classical.choose (hmem a ha)
  have hπ : ∀ a (ha : a ∈ P), π a ha ∈ S ∧ π a ha < a.1 ∧ g (π a ha, a.2) = g a :=
    fun a ha => Classical.choose_spec (hmem a ha)
  simp only [U, mem_biUnion, mem_powersetCard]
  refine ⟨P, ⟨hPQ.trans (filter_subset _ _), hPc⟩, π, ?_, ?_⟩
  · rw [mem_pi]; intro a ha; exact (hπ a ha).1
  · simp only [Ev, mem_filter, mem_univ, true_and]
    intro a ha; exact (hπ a ha).2

lemma card_U (S : Finset (Fin n)) (t : ℕ) :
    (U (d := d) (q := q) S t).card ≤ (S.card * d).choose t * S.card ^ t * q ^ (n * d - t) := by
  unfold U
  refine (card_biUnion_le).trans ?_
  have : ∀ P ∈ powersetCard t (S ×ˢ (univ : Finset (Fin d))),
      ((P.pi (fun _ => S)).biUnion (fun π => Ev (q := q) P π)).card ≤
        S.card ^ t * q ^ (n * d - t) := by
    intro P hP
    rw [mem_powersetCard] at hP
    refine (card_biUnion_le).trans ?_
    calc ∑ π ∈ P.pi (fun _ => S), (Ev (q := q) P π).card
        ≤ ∑ π ∈ P.pi (fun _ => S), q ^ (n * d - t) := by
          apply sum_le_sum; intro π _; rw [← hP.2]; exact card_Ev P π
      _ = S.card ^ t * q ^ (n * d - t) := by
          rw [sum_const, card_pi, prod_const, hP.2, smul_eq_mul]
  calc _ ≤ ∑ P ∈ powersetCard t (S ×ˢ (univ : Finset (Fin d))), S.card ^ t * q ^ (n * d - t) :=
        sum_le_sum this
    _ = _ := by
        rw [sum_const, card_powersetCard, card_product, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_assoc]

noncomputable def BadS (ε : ℝ) (S : Finset (Fin n)) : Finset (Fin n × Fin d → Fin q) :=
  univ.filter (fun g => ((nbhd (graphOf g) S).card : ℝ) ≤ (1 - ε) * (d : ℝ) * (S.card : ℝ))

lemma BadS_subset (ε : ℝ) (S : Finset (Fin n)) :
    BadS (d := d) (q := q) ε S ⊆ U S ⌈ε * d * S.card⌉₊ := by
  intro g hg
  simp only [BadS, mem_filter, mem_univ, true_and] at hg
  apply mem_U
  have h1 := card_le_nbhd_add_Q g S
  rw [Nat.ceil_le]
  have h2 : ((S.card * d : ℕ) : ℝ) ≤ (nbhd (graphOf g) S).card + (Q S g).card := by
    exact_mod_cast h1
  push_cast at h2
  nlinarith


lemma term_bound (n k s d q L : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hs1 : 1 ≤ s)
    (hsk : s ≤ k) (hL : 1 ≤ L) (hLd : (L : ℝ) ≤ ε * d) (hq : 8 * (k : ℝ) ≤ ε * q)
    (hLn : 2 * (n : ℝ) ≤ k * 2 ^ (L - 1)) :
    (n.choose s : ℝ) * ((s * d).choose ⌈ε * d * s⌉₊ : ℝ) * (s : ℝ) ^ ⌈ε * d * s⌉₊ /
      (q : ℝ) ^ ⌈ε * d * s⌉₊ ≤ (1 / 2) ^ s := by
  set t := ⌈ε * d * s⌉₊ with ht_def
  have ht : ε * d * s ≤ t := Nat.le_ceil _
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hLs : (L : ℝ) * s ≤ t := by nlinarith
  have hLs_nat : L * s ≤ t := by exact_mod_cast hLs
  have htpos : (0 : ℝ) < t := by nlinarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hs1.trans hsk
  have hsk' : (s : ℝ) ≤ k := by exact_mod_cast hsk
  have hqpos : (0 : ℝ) < q := by
    by_contra h; push Not at h; nlinarith
  set E := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  have hE1 : E < 2.7182818286 := Real.exp_one_lt_d9
  -- n choose s
  have hfs : (s : ℝ) ^ s / s.factorial ≤ E ^ s := by
    rw [hE, Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp _ (by positivity) s
  have hb1 : (n.choose s : ℝ) ≤ (E * n / s) ^ s := by
    have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    have h2 : (n : ℝ) ^ s / s.factorial = ((n : ℝ) / s) ^ s * ((s : ℝ) ^ s / s.factorial) := by
      have : (s : ℝ) ≠ 0 := by positivity
      rw [div_pow]; field_simp
    have h3 : ((n : ℝ) / s) ^ s * ((s : ℝ) ^ s / s.factorial) ≤ ((n : ℝ) / s) ^ s * E ^ s :=
      mul_le_mul_of_nonneg_left hfs (by positivity)
    calc (n.choose s : ℝ) ≤ ((n : ℝ) / s) ^ s * E ^ s := h1.trans (h2 ▸ h3)
      _ = (E * n / s) ^ s := by rw [← mul_pow]; ring_nf
  -- (s d) choose t
  have hft : (t : ℝ) ^ t / t.factorial ≤ E ^ t := by
    rw [hE, Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp _ (by positivity) t
  have hb2 : ((s * d).choose t : ℝ) ≤ (E * (s * d) / t) ^ t := by
    have h1 : ((s * d).choose t : ℝ) ≤ ((s * d : ℕ) : ℝ) ^ t / t.factorial :=
      Nat.choose_le_pow_div t (s * d)
    have h2 : ((s * d : ℕ) : ℝ) ^ t / t.factorial =
        (((s : ℝ) * d) / t) ^ t * ((t : ℝ) ^ t / t.factorial) := by
      have : (t : ℝ) ≠ 0 := by positivity
      push_cast
      rw [div_pow]; field_simp
    have h3 : (((s : ℝ) * d) / t) ^ t * ((t : ℝ) ^ t / t.factorial) ≤
        (((s : ℝ) * d) / t) ^ t * E ^ t :=
      mul_le_mul_of_nonneg_left hft (by positivity)
    calc ((s * d).choose t : ℝ) ≤ (((s : ℝ) * d) / t) ^ t * E ^ t := h1.trans (h2 ▸ h3)
      _ = (E * (s * d) / t) ^ t := by rw [← mul_pow]; ring_nf
  set β := E * s / (8 * k) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ E / 8 := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hβ2 : β ≤ 1 := by linarith
  have hX : E * (s * d) / t * s / q ≤ β := by
    rw [show E * (↑s * ↑d) / ↑t * ↑s / ↑q = E * (s * d) * s / (t * q) by field_simp, hβ,
      div_le_div_iff₀ (by positivity) (by positivity)]
    -- E * (s*d) * s * (8k) ≤ E * s * (t * q)
    have key : 8 * (k : ℝ) * (d * s) ≤ t * q := by
      calc 8 * (k : ℝ) * (d * s) ≤ ε * q * (d * s) := by
            apply mul_le_mul_of_nonneg_right hq; positivity
        _ = (ε * d * s) * q := by ring
        _ ≤ t * q := by apply mul_le_mul_of_nonneg_right ht; positivity
    have hEs : 0 ≤ E * s := by positivity
    nlinarith
  have hb3 : ((s * d).choose t : ℝ) * (s : ℝ) ^ t / (q : ℝ) ^ t ≤ β ^ (L * s) := by
    calc ((s * d).choose t : ℝ) * (s : ℝ) ^ t / (q : ℝ) ^ t
        ≤ (E * (s * d) / t) ^ t * (s : ℝ) ^ t / (q : ℝ) ^ t := by
          gcongr
      _ = (E * (s * d) / t * s / q) ^ t := by rw [← mul_pow, ← div_pow]
      _ ≤ β ^ t := by apply pow_le_pow_left₀ (by positivity) hX
      _ ≤ β ^ (L * s) := pow_le_pow_of_le_one hβ0 hβ2 hLs_nat
  have hb4 : E * n / s * β ^ L ≤ 1 / 2 := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hLn
    have h1 : β ^ L' ≤ (1 / 2) ^ L' := by
      apply pow_le_pow_left₀ hβ0; linarith
    have h2 : (n : ℝ) * (1 / 2) ^ L' ≤ k / 2 := by
      have : (1 / 2 : ℝ) ^ L' * 2 ^ L' = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) L']
    have h3 : E * n / s * β = E ^ 2 * n / (8 * k) := by
      rw [hβ]; field_simp
    have hE2 : E ^ 2 < 8 := by nlinarith
    calc E * n / s * β ^ (L' + 1) = (E * n / s * β) * β ^ L' := by ring
      _ = E ^ 2 * n / (8 * k) * β ^ L' := by rw [h3]
      _ ≤ E ^ 2 * n / (8 * k) * (1 / 2) ^ L' := by
          apply mul_le_mul_of_nonneg_left h1; positivity
      _ = E ^ 2 / (8 * k) * (n * (1 / 2) ^ L') := by ring
      _ ≤ E ^ 2 / (8 * k) * (k / 2) := by
          apply mul_le_mul_of_nonneg_left h2; positivity
      _ = E ^ 2 / 16 := by field_simp; ring
      _ ≤ 1 / 2 := by linarith
  calc (n.choose s : ℝ) * ((s * d).choose t : ℝ) * (s : ℝ) ^ t / (q : ℝ) ^ t
      = (n.choose s : ℝ) * (((s * d).choose t : ℝ) * (s : ℝ) ^ t / (q : ℝ) ^ t) := by ring
    _ ≤ (E * n / s) ^ s * β ^ (L * s) := by
        apply mul_le_mul hb1 hb3 (by positivity) (by positivity)
    _ = (E * n / s * β ^ L) ^ s := by rw [mul_pow, ← pow_mul]
    _ ≤ (1 / 2) ^ s := by apply pow_le_pow_left₀ (by positivity) hb4

lemma geom_half (k : ℕ) : ∑ s ∈ Icc 1 k, (1 / 2 : ℝ) ^ s = 1 - (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring


lemma exists_good (n k d q L : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hL : 1 ≤ L) (hLd : (L : ℝ) ≤ ε * d) (hq : 8 * (k : ℝ) ≤ ε * q)
    (hLn : 2 * (n : ℝ) ≤ k * 2 ^ (L - 1)) :
    ∃ g : Fin n × Fin d → Fin q, ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k →
      (1 - ε) * (d : ℝ) * (S.card : ℝ) < ((nbhd (graphOf g) S).card : ℝ) := by
  classical
  set Bad := (Icc 1 k).biUnion (fun s => (powersetCard s (univ : Finset (Fin n))).biUnion
    (fun S => BadS (d := d) (q := q) ε S)) with hBad
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : (0 : ℝ) < q := by
    by_contra h; push Not at h; nlinarith
  have h1 : Bad.card ≤ ∑ s ∈ Icc 1 k, n.choose s * ((s * d).choose ⌈ε * d * s⌉₊ *
      s ^ ⌈ε * d * s⌉₊ * q ^ (n * d - ⌈ε * d * s⌉₊)) := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro s _
    refine card_biUnion_le.trans ?_
    calc ∑ S ∈ powersetCard s (univ : Finset (Fin n)), (BadS (d := d) (q := q) ε S).card
        ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin n)), ((s * d).choose ⌈ε * d * s⌉₊ *
            s ^ ⌈ε * d * s⌉₊ * q ^ (n * d - ⌈ε * d * s⌉₊)) := by
          apply sum_le_sum; intro S hS
          rw [mem_powersetCard] at hS
          have := (card_le_card (BadS_subset (d := d) (q := q) ε S)).trans (card_U S _)
          rw [hS.2] at this; exact this
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have hterm : ∀ s ∈ Icc 1 k, ((n.choose s * ((s * d).choose ⌈ε * d * s⌉₊ *
      s ^ ⌈ε * d * s⌉₊ * q ^ (n * d - ⌈ε * d * s⌉₊)) : ℕ) : ℝ) ≤ (q : ℝ) ^ (n * d) * (1 / 2) ^ s := by
    intro s hs
    rw [mem_Icc] at hs
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs.2.trans hkn
    have htle : ⌈ε * d * s⌉₊ ≤ n * d := by
      rw [Nat.ceil_le]; push_cast
      have hd0 : (0 : ℝ) ≤ d := by positivity
      have hs0 : (0 : ℝ) ≤ s := by positivity
      nlinarith [mul_nonneg hd0 hs0]
    have tb := term_bound n k s d q L ε hε hε1 hs.1 hs.2 hL hLd hq hLn
    push_cast
    rw [pow_sub₀ _ (ne_of_gt hq0) htle]
    calc _ = (q : ℝ) ^ (n * d) * ((n.choose s : ℝ) * ((s * d).choose ⌈ε * d * s⌉₊ : ℝ) *
          (s : ℝ) ^ ⌈ε * d * s⌉₊ / (q : ℝ) ^ ⌈ε * d * s⌉₊) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left tb (by positivity)
  have hcard : Bad.card < (univ : Finset (Fin n × Fin d → Fin q)).card := by
    have hu : ((univ : Finset (Fin n × Fin d → Fin q)).card : ℝ) = (q : ℝ) ^ (n * d) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]; push_cast; ring
    have : (Bad.card : ℝ) < ((univ : Finset (Fin n × Fin d → Fin q)).card : ℝ) := by
      rw [hu]
      calc (Bad.card : ℝ) ≤ ((∑ s ∈ Icc 1 k, n.choose s * ((s * d).choose ⌈ε * d * s⌉₊ *
            s ^ ⌈ε * d * s⌉₊ * q ^ (n * d - ⌈ε * d * s⌉₊)) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ s ∈ Icc 1 k, (q : ℝ) ^ (n * d) * (1 / 2) ^ s := by
            rw [Nat.cast_sum]; exact sum_le_sum hterm
        _ = (q : ℝ) ^ (n * d) * (1 - (1 / 2) ^ k) := by rw [← mul_sum, geom_half]
        _ < (q : ℝ) ^ (n * d) := by
            have : 0 < (1 / 2 : ℝ) ^ k := by positivity
            nlinarith [pow_pos hq0 (n * d)]
    exact_mod_cast this
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨g, fun S hS hSk => ?_⟩
  by_contra hcon
  push Not at hcon
  apply hg
  simp only [hBad, mem_biUnion, mem_Icc, mem_powersetCard]
  refine ⟨S.card, ⟨hS.card_pos, hSk⟩, S, ⟨subset_univ _, rfl⟩, ?_⟩
  simp only [BadS, mem_filter, mem_univ, true_and]
  exact hcon

lemma nbhd_union {n m : ℕ} (E : Finset (Fin n × Fin m)) (S T : Finset (Fin n)) :
    nbhd E (S ∪ T) = nbhd E S ∪ nbhd E T := by
  unfold nbhd
  rw [← image_union, ← filter_or]
  congr 1
  ext e; simp [mem_union]

lemma part2 : ¬ (∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), 1 ≤ k → 2 * k ≤ n → 0 < ε → ε < 1 →
      ∃ (d m : ℕ) (E : Finset (Fin n × Fin m)), m < n ∧ IsLeftRegular E d ∧
        IsExpander E d k ε ∧
        (d : ℝ) ≤ C * Real.log ((n : ℝ) / (k : ℝ)) / ε ∧
        (m : ℝ) ≤ C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2) := by
  rintro ⟨C, _, h⟩
  obtain ⟨d, m, E, hm, hreg, hexp, -, -⟩ := h 4 2 (1 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hle : ∀ S : Finset (Fin 4), (nbhd E S).card ≤ m := fun S =>
    (card_le_univ _).trans (by simp)
  -- d ≤ 1
  have h01 := hexp {0, 1} (by simp) (by decide)
  have hc01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  rw [hc01] at h01
  have hm3 : ((nbhd E {0, 1}).card : ℝ) ≤ 3 := by
    have := hle {0, 1}; have : (nbhd E {0, 1}).card ≤ 3 := by omega
    exact_mod_cast this
  have hd1 : d ≤ 1 := by
    by_contra hd; push Not at hd
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h01
    nlinarith
  -- d ≥ 1
  have h0 := hexp {0} (by simp) (by decide)
  rw [hreg 0] at h0
  have hd0 : d ≠ 0 := by
    rintro rfl; simp at h0
  have hd : d = 1 := by omega
  subst hd
  have hone : ∀ a : Fin 4, ∃ x, nbhd E {a} = {x} := fun a => card_eq_one.1 (hreg a)
  choose f hf using hone
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hab' := hexp {a, b} (by simp) (by
      rw [card_insert_of_notMem (by simpa using hne)]; simp)
    rw [card_insert_of_notMem (by simpa using hne), card_singleton,
      insert_eq, nbhd_union, hf a, hf b, hab] at hab'
    simp at hab'
    norm_num at hab'
  have := Fintype.card_le_of_injective f hinj
  simp at this
  omega


lemma part1 : ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), 1 ≤ k → 2 * k ≤ n → 0 < ε → ε < 1 →
      ∃ (d m : ℕ) (E : Finset (Fin n × Fin m)), IsLeftRegular E d ∧ IsExpander E d k ε ∧
        (d : ℝ) ≤ C * Real.log ((n : ℝ) / (k : ℝ)) / ε ∧
        (m : ℝ) ≤ C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2 := by
  refine ⟨72, by norm_num, ?_⟩
  intro n k ε hk hkn hε hε1
  set r := n / k with hr
  set N0 := Nat.log 2 r with hN0
  set L := N0 + 3 with hL
  set d := ⌈(L : ℝ) / ε⌉₊ with hd
  set q := ⌈8 * (k : ℝ) / ε⌉₊ with hq
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLd : (L : ℝ) ≤ ε * d := by
    have := Nat.le_ceil ((L : ℝ) / ε)
    rw [div_le_iff₀ hε] at this; linarith
  have hqe : 8 * (k : ℝ) ≤ ε * q := by
    have := Nat.le_ceil (8 * (k : ℝ) / ε)
    rw [div_le_iff₀ hε] at this; linarith
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hLn : 2 * (n : ℝ) ≤ k * 2 ^ (L - 1) := by
    have h1 : r < 2 ^ (N0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
    have h2 : n % k < k := Nat.mod_lt _ (by omega)
    have h3 : k * r + n % k = n := Nat.div_add_mod n k
    have h4 : 2 * n ≤ k * 2 ^ (L - 1) := by
      have hL1 : L - 1 = (N0 + 1) + 1 := by omega
      rw [hL1, pow_succ]
      have : k * (r + 1) ≤ k * 2 ^ (N0 + 1) := Nat.mul_le_mul_left _ h1
      nlinarith
    exact_mod_cast h4
  obtain ⟨g, hg⟩ := exists_good n k d q L ε hε hε1 hk (by omega) (by omega) hLd hqe hLn
  refine ⟨d, d * q, graphOf g, regular_graphOf g, hg, ?_, ?_⟩
  · -- bounds
    set ℓ := Real.log ((n : ℝ) / (k : ℝ)) with hℓ
    have hnk : (2 : ℝ) ≤ (n : ℝ) / k := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by omega : 2 * k ≤ n)
    have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hℓ2 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hnk
    have hN0l : (N0 : ℝ) * Real.log 2 ≤ ℓ := by
      have h1 : 2 ^ N0 ≤ r := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ N0 : ℕ) : ℝ) ≤ (n : ℝ) / k := by
        calc ((2 ^ N0 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
          _ ≤ (n : ℝ) / k := Nat.cast_div_le
      have h3 := Real.log_le_log (by positivity) h2
      push_cast at h3
      rwa [Real.log_pow] at h3
    have hL6 : (L : ℝ) ≤ 6 * ℓ := by
      have : (L : ℝ) = N0 + 3 := by rw [hL]; push_cast; ring
      rw [this]
      nlinarith
    have hdε : (d : ℝ) * ε ≤ 8 * ℓ := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (L : ℝ) / ε)
      rw [← hd] at this
      have h' : (d : ℝ) * ε < ((L : ℝ) / ε + 1) * ε := by
        apply mul_lt_mul_of_pos_right this hε
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε)] at h'
      linarith
    rw [le_div_iff₀ hε]
    nlinarith
  · set ℓ := Real.log ((n : ℝ) / (k : ℝ)) with hℓ
    have hnk : (2 : ℝ) ≤ (n : ℝ) / k := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by omega : 2 * k ≤ n)
    have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hℓ2 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hnk
    have hN0l : (N0 : ℝ) * Real.log 2 ≤ ℓ := by
      have h1 : 2 ^ N0 ≤ r := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ N0 : ℕ) : ℝ) ≤ (n : ℝ) / k := by
        calc ((2 ^ N0 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
          _ ≤ (n : ℝ) / k := Nat.cast_div_le
      have h3 := Real.log_le_log (by positivity) h2
      push_cast at h3
      rwa [Real.log_pow] at h3
    have hL6 : (L : ℝ) ≤ 6 * ℓ := by
      have : (L : ℝ) = N0 + 3 := by rw [hL]; push_cast; ring
      rw [this]
      nlinarith
    have hdε : (d : ℝ) * ε ≤ 8 * ℓ := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (L : ℝ) / ε)
      rw [← hd] at this
      have h' : (d : ℝ) * ε < ((L : ℝ) / ε + 1) * ε := by
        apply mul_lt_mul_of_pos_right this hε
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε)] at h'
      linarith
    have hqε : (q : ℝ) * ε ≤ 9 * k := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ) / ε)
      rw [← hq] at this
      have h' : (q : ℝ) * ε < (8 * (k : ℝ) / ε + 1) * ε := by
        apply mul_lt_mul_of_pos_right this hε
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε)] at h'
      linarith
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have hd0 : (0 : ℝ) ≤ d * ε := by positivity
    have hq0 : (0 : ℝ) ≤ q * ε := by positivity
    have := mul_le_mul hdε hqε hq0 (by linarith)
    nlinarith

end OMA.MO169123

theorem OMA.solution : type_of% @OMA.S_mo_169123.main :=
  ⟨OMA.MO169123.part1, OMA.MO169123.part2⟩
