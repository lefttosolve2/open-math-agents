import FormalConjectures.ErdosProblems.«627»

open Filter SimpleGraph Finset
open scoped Asymptotics Classical

namespace E627

abbrev Pr (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def tg {n : ℕ} (c : Pr n → Bool) : SimpleGraph (Fin n) where
  Adj u v := if h : u < v then c ⟨(u, v), h⟩ = true else if h' : v < u then c ⟨(v, u), h'⟩ = true else False
  symm := ⟨fun u v huv ↦ by
    by_cases h1 : u < v
    · simp only [h1, not_lt_of_gt h1, ↓reduceDIte] at huv ⊢; exact huv
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at huv ⊢; exact huv
      · simp only [h1, h2, ↓reduceDIte] at huv⟩
  loopless := ⟨fun u ↦ by simp⟩

lemma tg_adj {n : ℕ} (c : Pr n → Bool) {u v : Fin n} (h : u < v) : (tg c).Adj u v ↔ c ⟨(u, v), h⟩ = true := by simp [tg, h]
lemma tgc_adj {n : ℕ} (c : Pr n → Bool) {u v : Fin n} (h : u < v) : (tg c)ᶜ.Adj u v ↔ c ⟨(u, v), h⟩ = false := by
  simp [compl_adj, ne_of_lt h, tg, h]

def pi {n : ℕ} (s : Finset (Fin n)) : Finset (Pr n) := univ.filter fun p ↦ p.1.1 ∈ s ∧ p.1.2 ∈ s

lemma pi_c {n : ℕ} (s : Finset (Fin n)) : (pi s).card = s.card * (s.card - 1) / 2 := by
  have hb : (pi s).card = (s.powersetCard 2).card := by
    refine card_bij (fun p _ ↦ {p.1.1, p.1.2}) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) fun t ht ↦ ?_
    · simp only [pi, mem_filter, mem_univ, true_and] at hp
      exact mem_powersetCard.mpr ⟨insert_subset hp.1 (singleton_subset_iff.mpr hp.2), card_pair p.2.ne⟩
    · have hm1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := h ▸ mem_insert_self p₁.1.1 {p₁.1.2}
      have hm2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self p₁.1.2)
      simp only [mem_insert, mem_singleton] at hm1 hm2
      have hp1 := p₁.2; have hp2 := p₂.2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exfalso; rw [h1, h2] at hp1; exact lt_irrefl _ hp1
      · exact Subtype.ext (Prod.ext h1 h2)
      · exfalso; rw [h1, h2] at hp1; exact lt_asymm hp1 hp2
      · exfalso; rw [h1, h2] at hp1; exact lt_irrefl _ hp1
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
      have hst := (mem_powersetCard.mp ht).1
      rcases hab.lt_or_gt with h | h
      · exact ⟨⟨(a, b), h⟩, by simp [pi, hst (mem_insert_self a {b}), hst (mem_insert_of_mem (mem_singleton_self b))], rfl⟩
      · exact ⟨⟨(b, a), h⟩, by simp [pi, hst (mem_insert_self a {b}), hst (mem_insert_of_mem (mem_singleton_self b))], by simp [pair_comm a b]⟩
  rw [hb, card_powersetCard, Nat.choose_two_right]

def mg {n : ℕ} (s : Finset (Fin n)) (b : Bool) : Finset (Pr n → Bool) := univ.filter fun c ↦ ∀ p ∈ pi s, c p = b

lemma mg_cm {n : ℕ} (s : Finset (Fin n)) (b : Bool) : (mg s b).card * 2 ^ (pi s).card ≤ 2 ^ Fintype.card (Pr n) := by
  let res (c : Pr n → Bool) (p : {p : Pr n // p ∉ pi s}) : Bool := c p.1
  have hinj : Set.InjOn res (mg s b) := fun c₁ hc₁ c₂ hc₂ heq ↦ funext fun p ↦ by
    simp only [mem_coe, mg, mem_filter, mem_univ, true_and] at hc₁ hc₂
    by_cases hp : p ∈ pi s
    · rw [hc₁ p hp, hc₂ p hp]
    · exact congrFun heq ⟨p, hp⟩
  have hle : (mg s b).card ≤ Fintype.card ({p : Pr n // p ∉ pi s} → Bool) := by
    simpa [card_univ] using card_le_card_of_injOn res (fun _ _ ↦ mem_univ _) hinj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe] at hle
  have hm := Nat.mul_le_mul_right (2 ^ (pi s).card) hle
  rwa [← pow_add, Nat.sub_add_cancel (card_le_univ (pi s))] at hm

lemma ex_rc {n k : ℕ} (hlt : 2 * n.choose k < 2 ^ (k * (k - 1) / 2)) :
    ∃ C : SimpleGraph (Fin n), ¬ (completeGraph (Fin k)).IsContained C ∧ ¬ (completeGraph (Fin k)).IsContained Cᶜ := by
  let Bad := ((univ : Finset (Fin n)).powersetCard k).biUnion fun s ↦ mg s true ∪ mg s false
  have hbm : Bad.card * 2 ^ (k * (k - 1) / 2) ≤ (2 * n.choose k) * 2 ^ Fintype.card (Pr n) := calc
    _ ≤ (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (mg s true ∪ mg s false).card) * 2 ^ (k * (k - 1) / 2) :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (mg s true ∪ mg s false).card * 2 ^ (k * (k - 1) / 2) := sum_mul _ _ _
    _ ≤ ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k, (2 * 2 ^ Fintype.card (Pr n)) := sum_le_sum fun s hs ↦ by
        rw [← show (pi s).card = k * (k - 1) / 2 by rw [pi_c, (mem_powersetCard.mp hs).2]]
        calc (mg s true ∪ mg s false).card * 2 ^ (pi s).card
            ≤ ((mg s true).card + (mg s false).card) * 2 ^ (pi s).card := Nat.mul_le_mul_right _ (card_union_le _ _)
          _ = (mg s true).card * 2 ^ (pi s).card + (mg s false).card * 2 ^ (pi s).card := Nat.add_mul _ _ _
          _ ≤ 2 ^ Fintype.card (Pr n) + 2 ^ Fintype.card (Pr n) := Nat.add_le_add (mg_cm s true) (mg_cm s false)
          _ = 2 * 2 ^ Fintype.card (Pr n) := by ring
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]; ring
  have hbm' := hbm.trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by positivity))
  have hblt : Bad.card < (univ : Finset (Pr n → Bool)).card := by
    rw [mul_comm (2 ^ (k * (k - 1) / 2))] at hbm'
    simpa [card_univ, Fintype.card_fun, Fintype.card_bool] using Nat.lt_of_mul_lt_mul_right hbm'
  obtain ⟨c, hc⟩ : ∃ c : Pr n → Bool, c ∉ Bad := by
    by_contra h; push Not at h; exact not_le_of_gt hblt (card_le_card fun c _ ↦ h c)
  have hno (H : SimpleGraph (Fin n)) (b : Bool) (hA : ∀ {u v} (h : u < v), H.Adj u v → c ⟨(u, v), h⟩ = b)
      (hm : ∀ s ∈ (univ : Finset (Fin n)).powersetCard k, c ∈ mg s b → False) (hf : (completeGraph (Fin k)).IsContained H) : False := by
    rcases (hf : Nonempty _) with ⟨f⟩
    let s : Finset (Fin n) := univ.image f
    have hsc : s.card = k := by dsimp only [s]; rw [← Copy.coe_toHom, card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
    refine hm s (mem_powersetCard.mpr ⟨subset_univ _, hsc⟩) (by
      simp only [mg, mem_filter, mem_univ, true_and]
      intro p hp; simp only [pi, mem_filter, mem_univ, true_and] at hp
      obtain ⟨i, _, hi⟩ := mem_image.mp hp.1; obtain ⟨j, _, hj⟩ := mem_image.mp hp.2
      exact hA p.2 (by rw [← hi, ← hj]; exact f.toHom.map_rel' fun h ↦ by subst h; exact ne_of_lt p.2 (hi.symm.trans hj)))
  exact ⟨tg c, hno (tg c) true (fun h ↦ (tg_adj c h).mp) fun s hs hm ↦ hc (mem_biUnion.mpr ⟨s, hs, mem_union_left _ hm⟩),
    hno (tg c)ᶜ false (fun h ↦ (tgc_adj c h).mp) fun s hs hm ↦ hc (mem_biUnion.mpr ⟨s, hs, mem_union_right _ hm⟩)⟩

lemma fp_lf (k : ℕ) (hk : 9 ≤ k) : 4 ^ k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ, Nat.factorial_succ, mul_comm (k + 1)]; exact Nat.mul_le_mul ih (by omega)

lemma r_thr (n t : ℕ) (ht : 5 ≤ t) (hn : n ≤ 2 ^ (t + 1)) : 2 * n.choose (2 * t) < 2 ^ ((2 * t) * (2 * t - 1) / 2) := by
  let k := 2 * t; have hk : 9 ≤ k := by dsimp [k]; omega
  have hch : 4 ^ k * n.choose k ≤ n ^ k :=
    (Nat.mul_le_mul_right _ (fp_lf k hk)).trans ((Nat.descFactorial_eq_factorial_mul_choose n k).symm ▸ Nat.descFactorial_le_pow n k)
  have hexp : 1 + (t + 1) * k < 2 * k + k * (k - 1) / 2 := by
    have h : k * (k - 1) / 2 = t * (2 * t - 1) := by rw [show k = 2 * t by rfl, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [h]; have := congrArg (t * ·) (by omega : 2 * t - 1 + 1 = 2 * t); dsimp [k] at *; nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := 4 ^ k)
  calc 4 ^ k * (2 * n.choose k) = 2 * (4 ^ k * n.choose k) := by ring
    _ ≤ 2 * n ^ k := Nat.mul_le_mul_left _ hch
    _ ≤ 2 * (2 ^ (t + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = 2 ^ (1 + (t + 1) * k) := by rw [pow_add 2 1 _, pow_one, pow_mul 2 (t + 1) k]
    _ < 2 ^ (2 * k + k * (k - 1) / 2) := Nat.pow_lt_pow_right (by decide) hexp
    _ = 4 ^ k * 2 ^ (k * (k - 1) / 2) := by rw [pow_add, pow_mul]; norm_num

lemma cl_lf {n k : ℕ} (G : SimpleGraph (Fin n)) (h : ¬ (completeGraph (Fin k)).IsContained G) : G.cliqueNum ≤ k := by
  by_contra! hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact hs.not_cliqueFree (CliqueFree.mono hlt.le (by by_contra hf; exact h ((G.not_cliqueFree_iff_top_isContained k).1 hf)))

lemma r_bd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (G : SimpleGraph (Fin n)) (hc : G.cliqueNum ≤ k) (hi : G.indepNum ≤ k) :
    (n : ℝ) / (k : ℝ) ^ 2 ≤ Erdos627.maxChromaticCliqueRatio n := by
  have one_le (H : SimpleGraph (Fin n)) : 1 ≤ H.cliqueNum := by
    simpa using (show H.IsClique (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) by simp).card_le_cliqueNum
  have hpω : 0 < (G.cliqueNum : ℝ) := by exact_mod_cast one_le G
  have hα : 0 < G.indepNum := (by decide : 0 < 1).trans_le (by simpa using one_le Gᶜ)
  have hcolor := card_div_indepNum_le_chromaticNumber (G := G)
  rw [← ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩)] at hcolor
  have hnn := (div_le_iff₀ (show 0 < (G.indepNum : ℚ≥0) by exact_mod_cast hα)).mp
    (Nat.ceil_le.mp (by simpa [Nat.card_eq_fintype_card] using hcolor))
  have hnk : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * k :=
    by exact_mod_cast (show n ≤ G.chromaticNumber.toNat * G.indepNum by exact_mod_cast hnn).trans (Nat.mul_le_mul_left _ hi)
  have hr : (n : ℝ) / (k : ℝ) ^ 2 ≤ (G.chromaticNumber.toNat : ℝ) / G.cliqueNum := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hk : 0 < (k : ℝ))) hpω]
    calc (n : ℝ) * G.cliqueNum ≤ (n : ℝ) * k := by gcongr
      _ ≤ ((G.chromaticNumber.toNat : ℝ) * k) * k := by gcongr
      _ = _ := by ring
  exact le_ciSup_of_le (Set.finite_range _).bddAbove G hr

lemma lo_est : type_of% @Erdos627.erdos_627.variants.lower := fun ε hε ↦ by
  filter_upwards [eventually_ge_atTop 32] with n hn
  let t := Nat.log 2 n
  have ht : 5 ≤ t := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hn)
  obtain ⟨G, hG, hG'⟩ := ex_rc (r_thr n t ht (Nat.lt_pow_succ_log_self (by decide) n).le)
  have hmax := r_bd (by omega) (by omega) G (cl_lf G hG) (by simpa using cl_lf Gᶜ hG')
  have htl : (t : ℝ) ≤ Real.logb 2 n := by simpa [t, Nat.log2_eq_log_two] using Real.log2_le_logb n
  have hL : 0 < Real.logb 2 n := (by exact_mod_cast (by omega : 0 < t) : 0 < (t : ℝ)).trans_le htl
  calc _ ≤ (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 n ^ 2) := by gcongr; linarith
    _ = (n : ℝ) / (2 * Real.logb 2 n) ^ 2 := by ring
    _ ≤ (n : ℝ) / ((2 * t : ℕ) : ℝ) ^ 2 := by push_cast; gcongr
    _ ≤ _ := hmax

open Combinatorics.Diagonal in
lemma rc_s (s t : ℕ) : HasRamseyProperty ((s + t).choose s) (s + 1) (t + 1) := by
  induction s generalizing t with
  | zero => rw [Nat.choose_zero_right]; exact hasRamseyProperty_one_left (t + 1)
  | succ s ihs =>
    induction t with
    | zero => rw [Nat.add_zero, Nat.choose_self]; exact hasRamseyProperty_one_right (s + 2)
    | succ t iht =>
      have hp : ((s + 1) + (t + 1)).choose (s + 1) = (s + (t + 1)).choose s + ((s + 1) + t).choose (s + 1) := by
        rw [show (s + 1) + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ, show s + (t + 1) = (s + 1) + t by omega]
      rw [hp]; exact fun m c V hV ↦ HasRamseyProperty.step (ihs (t + 1)) iht (Nat.choose_pos (by omega)) c V hV

lemma i_cl {n s t : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hcl : G.cliqueNum ≤ s) (hn : (s + t).choose s ≤ S.card) :
    ∃ T ⊆ S, T.card = t + 1 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  let c (e : Finset (Fin n)) : Bool := decide (¬ G.IsClique (e : Set (Fin n)))
  obtain ⟨T, _, hT, hm⟩ | ⟨T, hTS, hT, hm⟩ := rc_s s t c S hn
  · have hTc : G.IsClique (T : Set (Fin n)) := fun x hx y hy hxy ↦ by
      simpa [c, isClique_pair, hxy] using hm {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [hxy])
    have := hTc.card_le_cliqueNum; omega
  · exact ⟨T, hTS, hT, fun x hx y hy hxy ↦ by
      simpa [c, isClique_pair, hxy] using hm {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [hxy])⟩

lemma gc6 {n m t : ℕ} (G : SimpleGraph (Fin n)) (ht : 1 ≤ t)
    (hlarge : ∀ S : Finset (Fin n), m ≤ S.card → ∃ T : Finset (Fin n), T ⊆ S ∧ t ≤ T.card ∧ G.IsIndepSet (T : Set (Fin n))) :
    G.chromaticNumber.toNat ≤ n / t + m := by
  let rec col (S : Finset (Fin n)) : (G.induce (S : Set (Fin n))).Colorable (S.card / t + m) := by
    by_cases hS : m ≤ S.card
    · obtain ⟨T, hTS, htT, hI⟩ := hlarge S hS
      let R := S \ T
      have hRT : R.card + T.card = S.card := card_sdiff_add_card_eq_card hTS
      have hlt : R.card < S.card := by omega
      obtain ⟨c⟩ := col R
      let f (x : (S : Set (Fin n))) : Fin ((R.card / t + m) + 1) :=
        if hx : x.val ∈ T then Fin.last _ else (c ⟨x.val, mem_sdiff.mpr ⟨x.property, hx⟩⟩).castSucc
      have hdiv : R.card / t + 1 ≤ S.card / t := (Nat.le_div_iff_mul_le ht).mpr (by
        rw [Nat.add_mul, Nat.one_mul]; have := Nat.div_mul_le_self R.card t; omega)
      refine Colorable.mono (by omega : R.card / t + m + 1 ≤ S.card / t + m) ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
      have hxy' : G.Adj x.val y.val := hxy
      by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
      · exact ((hI hx hy hxy'.ne) hxy').elim
      · simp only [f, dif_pos hx, dif_neg hy]; exact (Fin.castSucc_ne_last _).symm
      · simp [f, hx, hy, Fin.castSucc_ne_last]
      · simp only [f, dif_neg hx, dif_neg hy]
        exact (Fin.castSucc_injective _).ne (c.valid (show (G.induce (R : Set (Fin n))).Adj
          ⟨x.val, mem_sdiff.mpr ⟨x.property, hx⟩⟩ ⟨y.val, mem_sdiff.mpr ⟨y.property, hy⟩⟩ from hxy'))
    · exact Colorable.mono (by simpa using (Nat.le_of_lt (Nat.lt_of_not_ge hS)).trans (Nat.le_add_left m (S.card / t)))
        (G.induce (S : Set (Fin n))).colorable_of_fintype
  termination_by S.card
  let U : Finset (Fin n) := univ
  exact ENat.toNat_le_of_le_natCast (by simpa [U] using ((col U).of_hom
    ({toFun := fun x ↦ ⟨x, mem_univ x⟩, map_rel' := fun h ↦ h} : G →g G.induce (U : Set (Fin n)))).chromaticNumber_le)

lemma sh_r {n w cols : ℕ} (hn : 2 ≤ n) (hw : 0 < w) {r η : ℝ} (hr : 0 < r)
    (htail : (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ η * ((n : ℝ) / Real.logb 2 n ^ 2))
    (hc : ∀ t m : ℕ, Real.exp (2 * Real.log 2 * Real.sqrt ((w : ℝ) * t)) ≤ m → cols ≤ n / (t + 1) + m) :
    (cols : ℝ) / w ≤ (4 / r ^ 2 + η) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  let L := Real.logb 2 n; let u := (r * L) ^ 2 / (4 * w); let t := ⌊u⌋₊; let m := ⌈(n : ℝ) ^ r⌉₊
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : 0 < (n : ℝ) := by positivity
  have hL : 0 < L := div_pos (Real.log_pos hn') (Real.log_pos (by norm_num))
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hwt : (w : ℝ) * t ≤ (r * L) ^ 2 / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * (w : ℝ) by positivity)).mp (Nat.floor_le hu)
    dsimp [t, u] at *; linarith only [h]
  have hrt : Real.sqrt ((w : ℝ) * t) ≤ r * L / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hwt]⟩
  have hsc : Real.log 2 * L = Real.log n := by dsimp [L, Real.logb]; field_simp
  have hm : Real.exp (2 * Real.log 2 * Real.sqrt ((w : ℝ) * t)) ≤ m := calc
    _ ≤ Real.exp (2 * Real.log 2 * (r * L / 2)) := by gcongr
    _ = (n : ℝ) ^ r := by rw [Real.rpow_def_of_pos hn0, ← hsc]; congr 1; ring
    _ ≤ _ := Nat.le_ceil _
  have hcl : (cols : ℝ) ≤ (n : ℝ) / (t + 1) + m :=
    (by exact_mod_cast hc t m hm : (cols : ℝ) ≤ ((n / (t + 1) + m : ℕ) : ℝ)).trans
      (by push_cast; gcongr; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := t + 1))
  have hunit : (r * L) ^ 2 / 4 ≤ ((t : ℝ) + 1) * w := by
    have h := (div_lt_iff₀ (show 0 < (4 : ℝ) * w by positivity)).mp (Nat.lt_floor_add_one u)
    dsimp [t, u] at *; linarith only [h]
  have hmain : ((n : ℝ) / ((t : ℝ) + 1)) / w ≤ (4 / r ^ 2) * ((n : ℝ) / L ^ 2) := calc
    _ = (n : ℝ) / (((t : ℝ) + 1) * w) := div_div _ _ _
    _ ≤ (n : ℝ) / ((r * L) ^ 2 / 4) := div_le_div_of_nonneg_left hn0.le (by positivity) hunit
    _ = _ := by field_simp
  calc (cols : ℝ) / w ≤ ((n : ℝ) / ((t : ℝ) + 1) + m) / w := by gcongr
    _ ≤ _ := by rw [add_div, add_mul]; exact add_le_add hmain ((div_le_self (Nat.cast_nonneg _) hw1).trans htail)

section
open Real

private noncomputable def imb (x : ℝ) := log (1 + x) - x * log (1 + 1 / x)
private noncomputable def er_ (x : ℝ) := (log (1 + x) + x * log (1 + 1 / x)) / sqrt x

lemma lt_ {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x ∧
    HasDerivAt (fun y : ℝ ↦ y * log (1 + 1 / y)) (log (1 + 1 / x) - 1 / (1 + x)) x := by
  have hi := hasDerivAt_id x; have hc := hasDerivAt_const x (1 : ℝ)
  have h1 := (hc.fun_add hi).log (show (1 : ℝ) + x ≠ 0 by positivity)
  have h2 := (hc.fun_add (hc.fun_div hi hx.ne')).log (show (1 : ℝ) + 1 / x ≠ 0 by positivity)
  exact ⟨by simpa using h1, (hi.fun_mul h2).congr_deriv (by simp; field_simp; ring)⟩

lemma er_le {x : ℝ} (hx : 1 ≤ x) : er_ x ≤ 2 * log 2 := by
  have imb_nn {y : ℝ} (hy : 1 ≤ y) : 0 ≤ imb y := by
    have hd {z : ℝ} (hz : 0 < z) : HasDerivAt imb (2 / (1 + z) - log (1 + 1 / z)) z :=
      let ⟨h1, h2⟩ := lt_ hz; (h1.fun_sub h2).congr_deriv (by ring)
    have hmn : MonotoneOn imb (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z hz ↦ (hd (lt_of_lt_of_le zero_lt_one hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd (lt_of_lt_of_le zero_lt_one (interior_subset hz))).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        have hz1 : 1 ≤ z := interior_subset hz; have hz0 : 0 < z := by linarith
        rw [(hd hz0).deriv]
        have hlg := log_le_sub_one_of_pos (show 0 < (1 : ℝ) + 1 / z by positivity)
        have hs : 1 / z ≤ 2 / (1 + z) := (div_le_div_iff₀ hz0 (by positivity)).mpr (by linarith)
        linarith
    simpa [imb] using hmn (by simp : (1 : ℝ) ∈ Set.Ici 1) hy hy
  have hd {y : ℝ} (hy : 0 < y) : HasDerivAt er_ (-imb y / (2 * sqrt y * y)) y := by
    have ⟨h1, h2⟩ := lt_ hy
    refine (((h1.fun_add h2).congr_deriv (by ring) : HasDerivAt (fun z : ℝ ↦ log (1 + z) + z * log (1 + 1 / z)) (log (1 + 1 / y)) y).fun_div
      (hasDerivAt_sqrt hy.ne') (sqrt_pos.2 hy).ne').congr_deriv ?_
    unfold imb; field_simp; rw [sq_sqrt hy.le]; ring
  have han : AntitoneOn er_ (Set.Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun y hy ↦ (hd (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd (lt_of_lt_of_le zero_lt_one (interior_subset hy))).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by
      have hy1 : 1 ≤ y := interior_subset hy
      rw [(hd (lt_of_lt_of_le zero_lt_one hy1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (imb_nn hy1)) (by positivity)
  simpa [er_, two_mul, show (1 : ℝ) + 1 = 2 by norm_num] using han (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx

lemma be_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * log (1 + b / a) + b * log (1 + a / b) ≤ 2 * log 2 * sqrt (a * b) := by
  have el {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : u * log (1 + v / u) + v * log (1 + u / v) ≤ 2 * log 2 * sqrt (u * v) := by
    have hv := hu.trans_le huv; have h := er_le ((one_le_div hu).mpr huv)
    unfold er_ at h; rw [show 1 / (v / u) = u / v by field_simp] at h
    have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sqrt_pos.mpr (div_pos hv hu))).mp h) hu.le
    have hs : u * sqrt (v / u) = sqrt (u * v) := calc
      _ = sqrt (u ^ 2) * sqrt (v / u) := by rw [sqrt_sq hu.le]
      _ = _ := by rw [← sqrt_mul (sq_nonneg u)]; congr 1; field_simp
    calc _ = u * (log (1 + v / u) + (v / u) * log (1 + u / v)) := by field_simp
      _ ≤ u * (2 * log 2 * sqrt (v / u)) := hm
      _ = _ := by rw [← hs]; ring
  rcases le_total a b with hab | hba
  · exact el ha hab
  · simpa only [mul_comm b a, add_comm (b * _) (a * _)] using el hb hba

end

lemma cl_es (s t : ℕ) : ((s + t).choose s : ℝ) ≤ Real.exp (2 * Real.log 2 * Real.sqrt ((s : ℝ) * t)) := by
  obtain rfl | hs := Nat.eq_zero_or_pos s; · simp
  obtain rfl | ht := Nat.eq_zero_or_pos t; · simp
  let x := (s : ℝ); let y := (t : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr hs; have hy : 0 < y := Nat.cast_pos.mpr ht
  have htm : x ^ s * y ^ t * ((s + t).choose s : ℝ) ≤ (x + y) ^ (s + t) := by
    rw [add_pow]
    simpa using single_le_sum (f := fun i : ℕ ↦ x ^ i * y ^ (s + t - i) * ((s + t).choose i : ℝ))
      (fun _ _ ↦ by positivity) (mem_range.mpr (by omega : s < s + t + 1))
  have expd (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : u + v = u * Real.exp (Real.log (1 + v / u)) := by
    rw [Real.exp_log (by positivity)]; field_simp
  refine le_of_mul_le_mul_left (a := x ^ s * y ^ t) ?_ (by positivity)
  calc x ^ s * y ^ t * ((s + t).choose s : ℝ) ≤ (x + y) ^ (s + t) := htm
    _ = (x + y) ^ s * (y + x) ^ t := by rw [pow_add, add_comm y x]
    _ = (x * Real.exp (Real.log (1 + y / x))) ^ s * (y * Real.exp (Real.log (1 + x / y))) ^ t := by rw [expd x y hx hy, expd y x hy hx]
    _ = x ^ s * y ^ t * (Real.exp (Real.log (1 + y / x)) ^ s * Real.exp (Real.log (1 + x / y)) ^ t) := by rw [mul_pow, mul_pow]; ring
    _ = x ^ s * y ^ t * Real.exp (x * Real.log (1 + y / x) + y * Real.log (1 + x / y)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (be_le hx hy)) (by positivity)

lemma hi_est : type_of% @Erdos627.erdos_627.variants.upper := fun ε hε ↦ by
  let q := 4 / (4 + ε / 2)
  have hd : 0 < 4 + ε / 2 := by positivity
  have hq : 0 < q := div_pos (by norm_num) hd
  have hq1 : q < 1 := (div_lt_one hd).mpr (by linarith)
  let r := Real.sqrt q
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr1 : r < 1 := by nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
  have hcf : 4 / r ^ 2 + ε / 2 ≤ 4 + ε := by rw [Real.sq_sqrt hq.le]; dsimp [q]; rw [div_div_eq_mul_div]; linarith
  have hev : ∀ᶠ n : ℕ in atTop, (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ (ε / 2) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
    have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hr1)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < (ε / 2) * Real.log 2 ^ 2 / 2 by positivity)
    filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnp := zero_lt_one.trans hn1
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ (ε / 2) * Real.log 2 ^ 2 / 2 * ‖(n : ℝ) ^ (1 - r)‖ at hn
    rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnp.le _)] at hn
    have hc : (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ r := by
      have := Nat.ceil_lt_add_one (Real.rpow_nonneg hnp.le r); have := Real.one_le_rpow hn1.le hr.le; linarith
    have hrt : Real.logb 2 n ^ 2 ≤ ((ε / 2) / 2) * (n : ℝ) ^ (1 - r) := by rw [Real.logb, div_pow, div_le_iff₀ (sq_pos_of_pos hb)]; linarith
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (Real.logb_pos (by norm_num) hn1))]
    calc _ ≤ (2 * (n : ℝ) ^ r) * (((ε / 2) / 2) * (n : ℝ) ^ (1 - r)) := mul_le_mul hc hrt (sq_nonneg _) (by positivity)
      _ = (ε / 2) * ((n : ℝ) ^ r * (n : ℝ) ^ (1 - r)) := by ring
      _ = _ := by rw [← Real.rpow_add hnp, show r + (1 - r) = 1 by ring, Real.rpow_one]
  filter_upwards [eventually_ge_atTop 2, hev] with n hn hTail
  refine ciSup_le fun G ↦ ?_
  have hw : 0 < G.cliqueNum := by
    have hv : G.IsClique (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by simp
    change 1 ≤ G.cliqueNum; simpa using hv.card_le_cliqueNum
  refine (sh_r hn hw hr hTail fun t m hm ↦ gc6 G (by omega : 1 ≤ t + 1) fun S hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_right hcf (by positivity))
  have hs' : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hs
  have hsize : (G.cliqueNum + t).choose G.cliqueNum ≤ S.card := by
    exact_mod_cast (cl_es G.cliqueNum t).trans (hm.trans hs')
  obtain ⟨I, hI, hcard, hind⟩ := i_cl G S le_rfl hsize
  exact ⟨I, hI, hcard.ge, hind⟩

end E627

theorem OMA.solution : type_of% @Erdos627.erdos_627.variants.limit_bounds := fun L hlim ↦ by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / Real.logb 2 n ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
      (sq_pos_of_pos (Real.logb_pos (by norm_num) (by exact_mod_cast hn : (1 : ℝ) < n)))
  constructor
  · by_contra! h; let ε := (1 / 4 - L) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
    have hb : 1 / 4 - ε ≤ L := ge_of_tendsto hlim (by filter_upwards [E627.lo_est ε hε, hpos] with n hn hp; exact (le_div_iff₀ hp).mpr hn)
    dsimp [ε] at hb; linarith
  · by_contra! h; let ε := (L - 4) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
    have hb : L ≤ 4 + ε := le_of_tendsto hlim (by filter_upwards [E627.hi_est ε hε, hpos] with n hn hp; exact (div_le_iff₀ hp).mpr hn)
    dsimp [ε] at hb; linarith
