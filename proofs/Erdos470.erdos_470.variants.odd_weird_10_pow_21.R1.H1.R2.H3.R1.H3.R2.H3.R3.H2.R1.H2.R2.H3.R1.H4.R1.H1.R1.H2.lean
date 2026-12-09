import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1

/-!
Abundancy and subset-sum interval proof for
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H4.R1.H1.R1.H2`.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2Proof

open Finset ArithmeticFunction

private lemma ys_eq : ∀ {ys : List (ℕ × ℕ)}, ys.length = 3 →
    ∃ p1 e1 p2 e2 p3 e3, ys = [(p1, e1), (p2, e2), (p3, e3)]
  | [(p1, e1), (p2, e2), (p3, e3)], _ => ⟨p1, e1, p2, e2, p3, e3, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

private lemma xs_eq_of (p0 : ℕ) : ∀ {xs : List (ℕ × ℕ)},
    List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (p0, 1, false)] xs →
    ∃ e0, 1 ≤ e0 ∧ xs = [(3, 1), (5, 1), (7, 1), (11, 1), (p0, e0)]
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)], h => by
    simp only [List.forall₂_cons] at h
    rcases h with ⟨⟨_, h0a, _, h0t⟩, ⟨_, h1a, _, h1t⟩, ⟨_, h2a, _, h2t⟩,
      ⟨_, h3a, _, h3t⟩, ⟨_, h4a, h4lo, _⟩, _⟩
    have e0 : b0 = 1 := (h0t (by simp)).symm
    have e1 : b1 = 1 := (h1t (by simp)).symm
    have e2 : b2 = 1 := (h2t (by simp)).symm
    have e3 : b3 = 1 := (h3t (by simp)).symm
    subst e0 e1 e2 e3 h0a h1a h2a h3a h4a
    exact ⟨b4, h4lo, rfl⟩
  | [], h => by cases h
  | [_], h => by cases h with | cons _ h1 => cases h1
  | [_, _], h => by cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  | [_, _, _], h => by
    cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3
  | [_, _, _, _], h => by
    cases h with
    | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by
    cases h with
    | cons _ h1 =>
      cases h1 with
      | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4 with | cons _ h5 => cases h5

private lemma mul_geom_lt (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ k ∈ range (e + 1), p ^ k < p * p ^ e := by
  have h1 : (p - 1) * ∑ k ∈ range (e + 1), p ^ k = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ, mul_add, ih]
      have ha : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      have hc : p ^ (e + 1 + 1) = p * p ^ (e + 1) := pow_succ' p (e + 1)
      have hb : p ^ (e + 1) ≤ p * p ^ (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.sub_mul, one_mul, hc]
      omega
  have h2 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  rw [h1, ← pow_succ' p e]
  omega

private lemma sigma_step_lt {q p e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (hp : p.Prime) :
    (q - 1) * sigma 1 (p ^ e) < q * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have h1 := mul_geom_lt p e hp.two_le
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    rcases q with _ | q; · omega
    rcases p with _ | p; · omega
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h3 : 0 < q - 1 := by omega
  have h4 : 0 < p - 1 := by have := hp.two_le; omega
  have hm : (p - 1) * ((q - 1) * ∑ k ∈ range (e + 1), p ^ k) < (p - 1) * (q * p ^ e) := by
    calc (p - 1) * ((q - 1) * ∑ k ∈ range (e + 1), p ^ k)
        = (q - 1) * ((p - 1) * ∑ k ∈ range (e + 1), p ^ k) := by ring
      _ < ((q - 1) * p) * p ^ e := by
          rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h1 h3
      _ ≤ (q * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * (q * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hm

private lemma mul_lt_mul_nat {a b c d : ℕ} (h1 : a < b) (h2 : c < d) :
    a * c < b * d :=
  Nat.mul_lt_mul_of_lt_of_lt h1 h2

private lemma coprime_list_pow {p e : ℕ} (hp : p.Prime) : ∀ {ts : List (ℕ × ℕ)},
    (∀ x ∈ ts, x.1.Prime) → (∀ x ∈ ts, p < x.1) →
    Nat.Coprime (p ^ e) (ts.map fun (q, f) => q ^ f).prod
  | [], _, _ => by simp
  | (q, f) :: ts, hts, hlt => by
    have hq : q.Prime := hts (q, f) (by simp)
    have hne : p ≠ q := (hlt (q, f) (by simp)).ne
    have h1 : Nat.Coprime (p ^ e) (q ^ f) :=
      (hp.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow e f
    simp only [List.map_cons, List.prod_cons]
    exact h1.mul_right (coprime_list_pow hp
      (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)))

private lemma sigma_prod_eq : ∀ {l : List (ℕ × ℕ)},
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    sigma 1 (l.map fun (p, e) => p ^ e).prod =
      (l.map fun (p, e) => sigma 1 (p ^ e)).prod
  | [], _, _ => by simp
  | (p, e) :: ts, hpr, hpw => by
    simp only [List.pairwise_cons] at hpw
    have hp : p.Prime := hpr (p, e) (by simp)
    have hcop := coprime_list_pow (e := e) hp
      (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hpw.1
    have ih := sigma_prod_eq (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hpw.2
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih]

private def divs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def propDivs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def tailDivs1155 : List ℕ :=
  [3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private lemma divs1155_nodup : divs1155.Nodup := by decide
private lemma propDivs1155_nodup : propDivs1155.Nodup := by decide
private lemma tailDivs1155_nodup : tailDivs1155.Nodup := by decide

private def canSum : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => canSum ds t || (d ≤ t && canSum ds (t - d))

private lemma canSum_sound : ∀ {ds : List ℕ}, ds.Nodup →
    ∀ t : ℕ, canSum ds t = true →
    ∃ s ⊆ ds.toFinset, ∑ x ∈ s, x = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by simpa [canSum] using ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [canSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with h1 | ⟨hdt, hm⟩
    · obtain ⟨s, hs, hsum⟩ := canSum_sound hnd.2 t h1
      exact ⟨s, Finset.Subset.trans hs (by simp), hsum⟩
    · obtain ⟨s, hs, hsum⟩ := canSum_sound hnd.2 (t - d) hm
      have hdn : d ∉ s := fun hd_mem => hnd.1 (by simpa using hs hd_mem)
      refine ⟨insert d s, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert, List.toFinset_cons] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (hs hy)
      · rw [Finset.sum_insert hdn, hsum]
        omega

private def Covers (A : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → ∃ s ⊆ A, ∑ x ∈ s, x = t

private lemma covers_insert {A : Finset ℕ} {lo hi x : ℕ}
    (hcov : Covers A lo hi) (hx : x ∉ A) (hle : x ≤ hi - lo + 1) (hlohi : lo ≤ hi) :
    Covers (insert x A) lo (hi + x) := by
  intro t htlo hthi
  by_cases h1 : t ≤ hi
  · obtain ⟨s, hs, hsum⟩ := hcov t htlo h1
    exact ⟨s, Finset.Subset.trans hs (Finset.subset_insert _ _), hsum⟩
  · have htlo' : lo ≤ t - x := by omega
    have hthi' : t - x ≤ hi := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (t - x) htlo' hthi'
    have hxs : x ∉ s := fun hx' => hx (hs hx')
    refine ⟨insert x s, Finset.insert_subset_insert x hs, ?_⟩
    rw [Finset.sum_insert hxs, hsum]
    omega

private lemma covers_foldl_step {L : List ℕ} {A : Finset ℕ} {lo hi : ℕ}
    (hcov : Covers A lo hi) (hlohi : lo ≤ hi)
    (hnd : L.Nodup) (hdisj : ∀ x ∈ L, x ∉ A)
    (hbound : ∀ i : ℕ, (h : i < L.length) →
      L[i] ≤ (hi + (L.take i).sum) - lo + 1) :
    Covers (A ∪ L.toFinset) lo (hi + L.sum) := by
  induction L generalizing A hi with
  | nil => simpa using hcov
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxA : x ∉ A := hdisj x (by simp)
    have hxle : x ≤ hi - lo + 1 := by
      have hb := hbound 0 (by simp)
      simpa using hb
    have hcov1 : Covers (insert x A) lo (hi + x) :=
      covers_insert hcov hxA hxle hlohi
    have hdisj1 : ∀ y ∈ xs, y ∉ insert x A := by
      intro y hy hy_mem
      rw [Finset.mem_insert] at hy_mem
      rcases hy_mem with rfl | hyA
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hyA
    have hbound1 : ∀ i : ℕ, (h : i < xs.length) →
        xs[i] ≤ ((hi + x) + (xs.take i).sum) - lo + 1 := by
      intro i hi_lt
      have hb := hbound (i + 1) (by simpa using Nat.succ_lt_succ hi_lt)
      simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hb
    have hres := ih hcov1 (by omega) hnd.2 hdisj1 hbound1
    have hunion : insert x A ∪ xs.toFinset = A ∪ (x :: xs).toFinset := by
      ext y; simp [Finset.mem_union, Finset.mem_insert]
    rw [hunion] at hres
    rw [List.sum_cons, ← Nat.add_assoc]
    exact hres

private def base5 : List ℕ := [1, 3, 5, 7, 11]
private def rest10 : List ℕ := [15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private lemma covers_propDivs_low : Covers propDivs1155.toFinset 3 1146 := by
  have hb_nd : base5.Nodup := by decide
  have hr_nd : rest10.Nodup := by decide
  have hcov5 : Covers base5.toFinset 3 24 := by
    have hcheck : ∀ i : Fin 22, canSum base5 (3 + i.val) = true := by decide
    intro t hlo hhi
    have hc := hcheck ⟨t - 3, by omega⟩
    have heq : 3 + (t - 3) = t := by omega
    rw [heq] at hc
    exact canSum_sound hb_nd t hc
  have hdisj : ∀ x ∈ rest10, x ∉ base5.toFinset := by decide
  have hreq : ∀ i : Fin 10, rest10[i.val] ≤ 22 + (rest10.take i.val).sum := by decide
  have hbound : ∀ i : ℕ, (h : i < rest10.length) →
      rest10[i] ≤ (24 + (rest10.take i).sum) - 3 + 1 := by
    intro i hi
    have hi10 : i < 10 := by simpa [rest10] using hi
    have h1 := hreq ⟨i, hi10⟩
    dsimp only at h1
    omega
  have hcov := covers_foldl_step hcov5 (by omega) hr_nd hdisj hbound
  have hsum_eq : 24 + rest10.sum = 1146 := by decide
  have hunion : base5.toFinset ∪ rest10.toFinset = propDivs1155.toFinset := by decide
  rw [hsum_eq, hunion] at hcov
  exact hcov

private lemma covers_1155_low : Covers divs1155.toFinset 3 1146 := by
  have hsub : propDivs1155.toFinset ⊆ divs1155.toFinset := by decide
  intro t hlo hhi
  obtain ⟨s, hs, hsum⟩ := covers_propDivs_low t hlo hhi
  exact ⟨s, Finset.Subset.trans hs hsub, hsum⟩

private lemma covers_1155_high : Covers divs1155.toFinset 1158 2301 := by
  have h1155_notin : (1155 : ℕ) ∉ propDivs1155.toFinset := by decide
  have h1155_in : (1155 : ℕ) ∈ divs1155.toFinset := by decide
  have hsub : propDivs1155.toFinset ⊆ divs1155.toFinset := by decide
  intro t htlo hthi
  obtain ⟨s, hs, hsum⟩ := covers_propDivs_low (t - 1155) (by omega) (by omega)
  have hn : (1155 : ℕ) ∉ s := fun hm => h1155_notin (hs hm)
  refine ⟨insert 1155 s, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact h1155_in
    · exact hsub (hs hy')
  · rw [Finset.sum_insert hn, hsum]; omega

private lemma covers_1155_mod12 (t : ℕ) (ht : t ≤ 2304) (hmod : t % 12 = 6) :
    ∃ s ⊆ divs1155.toFinset, ∑ x ∈ s, x = t := by
  by_cases h1 : t ≤ 1146
  · exact covers_1155_low t (by omega) h1
  · exact covers_1155_high t (by omega) (by omega)

private lemma sum_map_mul (m : ℕ) : ∀ l : List ℕ, (l.map (· * m)).sum = l.sum * m
  | [] => by simp
  | x :: xs => by simp [sum_map_mul m xs]; ring

private lemma take_map_mul (m : ℕ) : ∀ (l : List ℕ) (i : ℕ),
    ((l.map (· * m)).take i).sum = (l.take i).sum * m
  | [], _ => by simp
  | _, 0 => by simp
  | x :: xs, i + 1 => by
    simp only [List.map_cons, List.take_succ_cons, List.sum_cons, take_map_mul m xs i]
    ring

private lemma covers_add_propDivs {A : Finset ℕ} {lo hi m : ℕ}
    (hcov : Covers A lo hi) (hlohi : lo ≤ hi) (hm0 : 0 < m)
    (hle : 2 * m ≤ hi - lo + 1)
    (hdisj : ∀ d ∈ propDivs1155, d * m ∉ A) :
    Covers (A ∪ (propDivs1155.map (· * m)).toFinset) lo (hi + 1149 * m) := by
  have hnd : (propDivs1155.map (· * m)).Nodup :=
    propDivs1155_nodup.map (fun a b hab => Nat.eq_of_mul_eq_mul_right hm0 hab)
  have hdisj' : ∀ x ∈ propDivs1155.map (· * m), x ∉ A := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact hdisj d hd
  have hreq : ∀ i : Fin 15, propDivs1155[i.val] ≤ 2 + (propDivs1155.take i.val).sum := by
    decide
  have hbound : ∀ i : ℕ, (hi_lt : i < (propDivs1155.map (· * m)).length) →
      (propDivs1155.map (· * m))[i] ≤
        (hi + ((propDivs1155.map (· * m)).take i).sum) - lo + 1 := by
    intro i hi_lt
    have hi15 : i < 15 := by simpa [propDivs1155] using hi_lt
    have h1 := hreq ⟨i, hi15⟩
    have h2 : propDivs1155[i] * m ≤ (2 + (propDivs1155.take i).sum) * m :=
      Nat.mul_le_mul_right m h1
    rw [List.getElem_map, take_map_mul]
    have h3 : (2 + (propDivs1155.take i).sum) * m = 2 * m + (propDivs1155.take i).sum * m := by ring
    omega
  have hres := covers_foldl_step hcov hlohi hnd hdisj' hbound
  have htot : (propDivs1155.map (· * m)).sum = 1149 * m := by
    rw [sum_map_mul]
    have : propDivs1155.sum = 1149 := by decide
    rw [this]
  rwa [htot] at hres

private lemma covers_add_tailDivs {A : Finset ℕ} {lo hi m : ℕ}
    (hcov : Covers A lo hi) (hlohi : lo ≤ hi) (hm0 : 0 < m)
    (hle : 3 * m ≤ hi - lo + 1)
    (hdisj : ∀ d ∈ tailDivs1155, d * m ∉ A) :
    Covers (A ∪ (tailDivs1155.map (· * m)).toFinset) lo (hi + 1148 * m) := by
  have hnd : (tailDivs1155.map (· * m)).Nodup :=
    tailDivs1155_nodup.map (fun a b hab => Nat.eq_of_mul_eq_mul_right hm0 hab)
  have hdisj' : ∀ x ∈ tailDivs1155.map (· * m), x ∉ A := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact hdisj d hd
  have hreq : ∀ i : Fin 14, tailDivs1155[i.val] ≤ 3 + (tailDivs1155.take i.val).sum := by
    decide
  have hbound : ∀ i : ℕ, (hi_lt : i < (tailDivs1155.map (· * m)).length) →
      (tailDivs1155.map (· * m))[i] ≤
        (hi + ((tailDivs1155.map (· * m)).take i).sum) - lo + 1 := by
    intro i hi_lt
    have hi14 : i < 14 := by simpa [tailDivs1155] using hi_lt
    have h1 := hreq ⟨i, hi14⟩
    have h2 : tailDivs1155[i] * m ≤ (3 + (tailDivs1155.take i).sum) * m :=
      Nat.mul_le_mul_right m h1
    rw [List.getElem_map, take_map_mul]
    have h3 : (3 + (tailDivs1155.take i).sum) * m = 3 * m + (tailDivs1155.take i).sum * m := by ring
    omega
  have hres := covers_foldl_step hcov hlohi hnd hdisj' hbound
  have htot : (tailDivs1155.map (· * m)).sum = 1148 * m := by
    rw [sum_map_mul]
    have : tailDivs1155.sum = 1148 := by decide
    rw [this]
  rwa [htot] at hres

private lemma covers_base {p0 p3 : ℕ} (hp0lo : 1447 ≤ p0) (hp0hi : p0 ≤ 1459)
    (hp3lo : p0 + 12 ≤ p3) (hp3hi : p3 ≤ 1905) :
    Covers (insert p3 (insert p0 divs1155.toFinset)) 1158 (2301 + p0) := by
  have hp0_mem : p0 ∉ divs1155.toFinset := by
    intro h
    have : ∀ d ∈ divs1155, d ≤ 1155 := by decide
    have := this p0 (by simpa using h)
    omega
  have hp3_mem : p3 ∉ insert p0 divs1155.toFinset := by
    intro h
    rw [Finset.mem_insert] at h
    rcases h with h1 | h2
    · omega
    · have : ∀ d ∈ divs1155, d ≤ 1155 := by decide
      have := this p3 (by simpa using h2)
      omega
  intro t htlo hthi
  by_cases h1 : t ≤ 2301
  · obtain ⟨s, hs, hsum⟩ := covers_1155_high t htlo h1
    exact ⟨s, Finset.Subset.trans hs (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)), hsum⟩
  · by_cases h2 : t ≤ p0 + 1146
    · have hlow_t : 3 ≤ t - p0 := by omega
      have hhi_t : t - p0 ≤ 1146 := by omega
      obtain ⟨s, hs, hsum⟩ := covers_1155_low (t - p0) hlow_t hhi_t
      have hp0s : p0 ∉ s := fun h => hp0_mem (hs h)
      refine ⟨insert p0 s, ?_, ?_⟩
      · exact Finset.Subset.trans (Finset.insert_subset_insert p0 hs) (Finset.subset_insert _ _)
      · rw [Finset.sum_insert hp0s, hsum]; omega
    · by_cases h3 : t ≤ p3 + 1146
      · have hlow_t : 3 ≤ t - p3 := by omega
        have hhi_t : t - p3 ≤ 1146 := by omega
        obtain ⟨s, hs, hsum⟩ := covers_1155_low (t - p3) hlow_t hhi_t
        have hp3s : p3 ∉ s := fun h => hp3_mem (Finset.mem_insert_of_mem (hs h))
        refine ⟨insert p3 s, ?_, ?_⟩
        · exact Finset.insert_subset_insert p3 (Finset.Subset.trans hs (Finset.subset_insert _ _))
        · rw [Finset.sum_insert hp3s, hsum]; omega
      · have hlow_t : 1158 ≤ t - p0 := by omega
        have hhi_t : t - p0 ≤ 2301 := by omega
        obtain ⟨s, hs, hsum⟩ := covers_1155_high (t - p0) hlow_t hhi_t
        have hp0s : p0 ∉ s := fun h => hp0_mem (hs h)
        refine ⟨insert p0 s, ?_, ?_⟩
        · exact Finset.Subset.trans (Finset.insert_subset_insert p0 hs) (Finset.subset_insert _ _)
        · rw [Finset.sum_insert hp0s, hsum]; omega

private lemma not_dvd_divs1155 {q d : ℕ} (hq : 1155 < q) (hd : d ∈ divs1155) : ¬ q ∣ d := by
  have hdpos : ∀ x ∈ divs1155, 0 < x ∧ x ≤ 1155 := by decide
  obtain ⟨hpos, _⟩ := hdpos d hd
  exact Nat.not_dvd_of_pos_of_lt hpos (by omega)

private lemma not_dvd_mul_prime_of_ne {q a : ℕ} (hq : q.Prime) (ha : a.Prime) (hne : q ≠ a) :
    ¬ q ∣ a := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq ha).mp hd)

private lemma prop_sub_divs : ∀ d ∈ propDivs1155, 0 < d ∧ d < 1155 ∧ d ∣ 1155 := by decide
private lemma tail_sub_divs : ∀ d ∈ tailDivs1155, 0 < d ∧ d < 1155 ∧ d ∣ 1155 := by decide
private lemma divs_sub_1155 : ∀ d ∈ divs1155, d ≤ 1155 ∧ d ∣ 1155 := by decide
private lemma prop_in_divs : ∀ d ∈ propDivs1155, d ∈ divs1155 := by decide
private lemma tail_in_divs : ∀ d ∈ tailDivs1155, d ∈ divs1155 := by decide
private lemma tail_ge3 : ∀ d ∈ tailDivs1155, 3 ≤ d := by decide

private lemma not_dvd_pair {q u v d : ℕ} (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (hqgt : 1155 < q) (hqu : q ≠ u) (hqv : q ≠ v) (hd : d ∈ propDivs1155) : ¬ q ∣ d * (u * v) := by
  intro h
  have hdd := prop_in_divs d hd
  rcases hq.dvd_mul.mp h with h1 | h2
  · exact not_dvd_divs1155 hqgt hdd h1
  · rcases hq.dvd_mul.mp h2 with h3 | h4
    · exact not_dvd_mul_prime_of_ne hq hu hqu h3
    · exact not_dvd_mul_prime_of_ne hq hv hqv h4

private lemma not_dvd_triple {q u v w d : ℕ} (hq : q.Prime) (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hqgt : 1155 < q) (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) (hd : d ∈ propDivs1155) :
    ¬ q ∣ d * (u * v * w) := by
  intro h
  have hdd := prop_in_divs d hd
  rcases hq.dvd_mul.mp h with h1 | h2
  · exact not_dvd_divs1155 hqgt hdd h1
  · rcases hq.dvd_mul.mp h2 with h3 | h4
    · rcases hq.dvd_mul.mp h3 with h5 | h6
      · exact not_dvd_mul_prime_of_ne hq hu hqu h5
      · exact not_dvd_mul_prime_of_ne hq hv hqv h6
    · exact not_dvd_mul_prime_of_ne hq hw hqw h4

private lemma covers_singles_stage
    (p0 p1 p2 p3 M n : ℕ)
    (hn_eq : n = 1155 * M) (hM_gt : 1 < M) (hp0123 : p0 * p1 * p2 * p3 ∣ M)
    (hp0lo : 1447 ≤ p0) (hp0hi : p0 ≤ 1459) (hp01 : p0 + 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp3lo : p0 + 12 ≤ p3) (hp3hi : p3 ≤ 1905)
    (pr0 : p0.Prime) (pr1 : p1.Prime) (pr2 : p2.Prime) (pr3 : p3.Prime) :
    ∃ A6 : Finset ℕ,
      let hi6 := 2301 + p0 + p1 + p2 + 1148 * p0 + 1148 * p1 + 1148 * p2 + 1148 * p3
      Covers A6 1158 hi6 ∧ A6 ⊆ n.properDivisors ∧
      ∀ y ∈ A6, ∀ {a b : ℕ}, a ∈ [p0, p1, p2, p3] → b ∈ [p0, p1, p2, p3] →
        a ≠ b → ¬ (a ∣ y ∧ b ∣ y) := by
  have mk_prop : ∀ d m, d < 1155 → d ∣ 1155 → m ∣ M → 0 < d * m → d * m ∈ n.properDivisors := by
    intro d m hdlt hddvd hm hpos
    rw [Nat.mem_properDivisors, hn_eq]
    refine ⟨mul_dvd_mul hddvd hm, ?_⟩
    obtain ⟨q, hq⟩ := hm
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq; omega
      · exact hqp
    rw [hq]
    calc d * m < 1155 * m := Nat.mul_lt_mul_of_pos_right hdlt hm0
      _ ≤ 1155 * (m * q) := Nat.mul_le_mul_left 1155 (Nat.le_mul_of_pos_right m hq0)
  have hA0 : Covers (insert p3 (insert p0 divs1155.toFinset)) 1158 (2301 + p0) :=
    covers_base hp0lo hp0hi hp3lo hp3hi
  have hp1_not_A0 : p1 ∉ insert p3 (insert p0 divs1155.toFinset) := by
    intro h
    simp only [Finset.mem_insert, List.mem_toFinset] at h
    rcases h with rfl | rfl | hd
    · omega
    · omega
    · exact not_dvd_divs1155 (by omega : 1155 < p1) hd (dvd_refl p1)
  have hA1 : Covers (insert p1 (insert p3 (insert p0 divs1155.toFinset))) 1158 (2301 + p0 + p1) :=
    covers_insert hA0 hp1_not_A0 (by omega) (by omega)
  have hp2_not_A1 : p2 ∉ insert p1 (insert p3 (insert p0 divs1155.toFinset)) := by
    intro h
    simp only [Finset.mem_insert, List.mem_toFinset] at h
    rcases h with rfl | rfl | rfl | hd
    · omega
    · omega
    · omega
    · exact not_dvd_divs1155 (by omega : 1155 < p2) hd (dvd_refl p2)
  set A2 := insert p2 (insert p1 (insert p3 (insert p0 divs1155.toFinset)))
  have hA2 : Covers A2 1158 (2301 + p0 + p1 + p2) :=
    covers_insert hA1 hp2_not_A1 (by omega) (by omega)
  have hA2_inv : ∀ y ∈ A2, (∃ d ∈ divs1155, y = d) ∨ y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 := by
    intro y hy
    simp only [A2, Finset.mem_insert, List.mem_toFinset] at hy
    rcases hy with rfl | rfl | rfl | rfl | hd
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨y, hd, rfl⟩
  have hA2_no_pair : ∀ y ∈ A2,
      (¬ p0 ∣ y ∨ y = p0) ∧ (¬ p1 ∣ y ∨ y = p1) ∧ (¬ p2 ∣ y ∨ y = p2) ∧ (¬ p3 ∣ y ∨ y = p3) := by
    intro y hy
    rcases hA2_inv y hy with ⟨d, hd, hy_eq⟩ | hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq]
    · exact ⟨Or.inl (not_dvd_divs1155 (by omega) hd),
        Or.inl (not_dvd_divs1155 (by omega) hd),
        Or.inl (not_dvd_divs1155 (by omega) hd),
        Or.inl (not_dvd_divs1155 (by omega) hd)⟩
    · exact ⟨Or.inr rfl, Or.inl (not_dvd_mul_prime_of_ne pr1 pr0 (by omega)),
        Or.inl (not_dvd_mul_prime_of_ne pr2 pr0 (by omega)),
        Or.inl (not_dvd_mul_prime_of_ne pr3 pr0 (by omega))⟩
    · exact ⟨Or.inl (not_dvd_mul_prime_of_ne pr0 pr1 (by omega)), Or.inr rfl,
        Or.inl (not_dvd_mul_prime_of_ne pr2 pr1 (by omega)),
        Or.inl (not_dvd_mul_prime_of_ne pr3 pr1 (by omega))⟩
    · exact ⟨Or.inl (not_dvd_mul_prime_of_ne pr0 pr2 (by omega)),
        Or.inl (not_dvd_mul_prime_of_ne pr1 pr2 (by omega)), Or.inr rfl,
        Or.inl (not_dvd_mul_prime_of_ne pr3 pr2 (by omega))⟩
    · exact ⟨Or.inl (not_dvd_mul_prime_of_ne pr0 pr3 (by omega)),
        Or.inl (not_dvd_mul_prime_of_ne pr1 pr3 (by omega)),
        Or.inl (not_dvd_mul_prime_of_ne pr2 pr3 (by omega)), Or.inr rfl⟩
  have hdisj_t0 : ∀ d ∈ tailDivs1155, d * p0 ∉ A2 := by
    intro d hd hmem
    rcases (hA2_no_pair _ hmem).1 with hnd | heq
    · exact hnd (dvd_mul_left _ _)
    · have := tail_ge3 d hd; have : 3 * p0 ≤ d * p0 := Nat.mul_le_mul_right _ this; omega
  set A3 := A2 ∪ (tailDivs1155.map (· * p0)).toFinset
  have hA3 : Covers A3 1158 (2301 + p0 + p1 + p2 + 1148 * p0) :=
    covers_add_tailDivs hA2 (by omega) (by omega) (by omega) hdisj_t0
  have hA3_no_123 : ∀ y ∈ A3, (¬ p1 ∣ y ∨ y = p1) ∧ (¬ p2 ∣ y ∨ y = p2) ∧ (¬ p3 ∣ y ∨ y = p3) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy2 | hy3
    · exact ⟨(hA2_no_pair y hy2).2.1, (hA2_no_pair y hy2).2.2.1, (hA2_no_pair y hy2).2.2.2⟩
    · rw [List.mem_toFinset, List.mem_map] at hy3
      obtain ⟨d, hd, rfl⟩ := hy3
      have hdd := tail_in_divs d hd
      exact ⟨Or.inl fun hp => (pr1.dvd_mul.mp hp).elim (not_dvd_divs1155 (by omega) hdd) (not_dvd_mul_prime_of_ne pr1 pr0 (by omega)),
        Or.inl fun hp => (pr2.dvd_mul.mp hp).elim (not_dvd_divs1155 (by omega) hdd) (not_dvd_mul_prime_of_ne pr2 pr0 (by omega)),
        Or.inl fun hp => (pr3.dvd_mul.mp hp).elim (not_dvd_divs1155 (by omega) hdd) (not_dvd_mul_prime_of_ne pr3 pr0 (by omega))⟩
  have hdisj_t1 : ∀ d ∈ tailDivs1155, d * p1 ∉ A3 := by
    intro d hd hmem
    rcases (hA3_no_123 _ hmem).1 with hnd | heq
    · exact hnd (dvd_mul_left _ _)
    · have := tail_ge3 d hd; have : 3 * p1 ≤ d * p1 := Nat.mul_le_mul_right _ this; omega
  set A4 := A3 ∪ (tailDivs1155.map (· * p1)).toFinset
  have hA4 : Covers A4 1158 (2301 + p0 + p1 + p2 + 1148 * p0 + 1148 * p1) :=
    covers_add_tailDivs hA3 (by omega) (by omega) (by omega) hdisj_t1
  have hA4_no_23 : ∀ y ∈ A4, (¬ p2 ∣ y ∨ y = p2) ∧ (¬ p3 ∣ y ∨ y = p3) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy3 | hy4
    · exact ⟨(hA3_no_123 y hy3).2.1, (hA3_no_123 y hy3).2.2⟩
    · rw [List.mem_toFinset, List.mem_map] at hy4
      obtain ⟨d, hd, rfl⟩ := hy4
      have hdd := tail_in_divs d hd
      exact ⟨Or.inl fun hp => (pr2.dvd_mul.mp hp).elim (not_dvd_divs1155 (by omega) hdd) (not_dvd_mul_prime_of_ne pr2 pr1 (by omega)),
        Or.inl fun hp => (pr3.dvd_mul.mp hp).elim (not_dvd_divs1155 (by omega) hdd) (not_dvd_mul_prime_of_ne pr3 pr1 (by omega))⟩
  have hdisj_t2 : ∀ d ∈ tailDivs1155, d * p2 ∉ A4 := by
    intro d hd hmem
    rcases (hA4_no_23 _ hmem).1 with hnd | heq
    · exact hnd (dvd_mul_left _ _)
    · have := tail_ge3 d hd; have : 3 * p2 ≤ d * p2 := Nat.mul_le_mul_right _ this; omega
  set A5 := A4 ∪ (tailDivs1155.map (· * p2)).toFinset
  have hA5 : Covers A5 1158 (2301 + p0 + p1 + p2 + 1148 * p0 + 1148 * p1 + 1148 * p2) :=
    covers_add_tailDivs hA4 (by omega) (by omega) (by omega) hdisj_t2
  have hA5_no_3 : ∀ y ∈ A5, ¬ p3 ∣ y ∨ y = p3 := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy4 | hy5
    · exact (hA4_no_23 y hy4).2
    · rw [List.mem_toFinset, List.mem_map] at hy5
      obtain ⟨d, hd, rfl⟩ := hy5
      have hdd := tail_in_divs d hd
      exact Or.inl fun hp => (pr3.dvd_mul.mp hp).elim (not_dvd_divs1155 (by omega) hdd) (not_dvd_mul_prime_of_ne pr3 pr2 (by omega))
  have hdisj_t3 : ∀ d ∈ tailDivs1155, d * p3 ∉ A5 := by
    intro d hd hmem
    rcases hA5_no_3 _ hmem with hnd | heq
    · exact hnd (dvd_mul_left _ _)
    · have := tail_ge3 d hd; have : 3 * p3 ≤ d * p3 := Nat.mul_le_mul_right _ this; omega
  set A6 := A5 ∪ (tailDivs1155.map (· * p3)).toFinset
  have hA6 : Covers A6 1158 (2301 + p0 + p1 + p2 + 1148 * p0 + 1148 * p1 + 1148 * p2 + 1148 * p3) :=
    covers_add_tailDivs hA5 (by omega) (by omega) (by omega) hdisj_t3
  have one_mem : ∀ q, q ∣ M → 0 < q → q ∈ n.properDivisors := by
    intro q hq hq0
    simpa using mk_prop 1 q (by omega) (by decide) hq (by omega)
  have list_tail : ∀ m, m ∣ M → 0 < m → (tailDivs1155.map (· * m)).toFinset ⊆ n.properDivisors := by
    intro m hm hm0 x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨hdpos, hdlt, hddvd⟩ := tail_sub_divs d hd
    exact mk_prop d m hdlt hddvd hm (Nat.mul_pos hdpos hm0)
  have hA2_sub : A2 ⊆ n.properDivisors := by
    intro y hy
    rcases hA2_inv y hy with ⟨d, hd, hy_eq⟩ | hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq]
    · obtain ⟨hle, hdvd⟩ := divs_sub_1155 d hd
      rw [Nat.mem_properDivisors, hn_eq]
      refine ⟨dvd_trans hdvd ⟨M, rfl⟩, ?_⟩
      calc d ≤ 1155 := hle
        _ = 1155 * 1 := (mul_one 1155).symm
        _ < 1155 * M := Nat.mul_lt_mul_of_pos_left hM_gt (by decide)
    · exact one_mem p0 (dvd_trans ⟨p1 * p2 * p3, by ring⟩ hp0123) (by omega)
    · exact one_mem p1 (dvd_trans ⟨p0 * p2 * p3, by ring⟩ hp0123) (by omega)
    · exact one_mem p2 (dvd_trans ⟨p0 * p1 * p3, by ring⟩ hp0123) (by omega)
    · exact one_mem p3 (dvd_trans ⟨p0 * p1 * p2, by ring⟩ hp0123) (by omega)
  have hA3_sub : A3 ⊆ n.properDivisors :=
    Finset.union_subset hA2_sub (list_tail p0 (dvd_trans ⟨p1 * p2 * p3, by ring⟩ hp0123) (by omega))
  have hA4_sub : A4 ⊆ n.properDivisors :=
    Finset.union_subset hA3_sub (list_tail p1 (dvd_trans ⟨p0 * p2 * p3, by ring⟩ hp0123) (by omega))
  have hA5_sub : A5 ⊆ n.properDivisors :=
    Finset.union_subset hA4_sub (list_tail p2 (dvd_trans ⟨p0 * p1 * p3, by ring⟩ hp0123) (by omega))
  have hA6_sub : A6 ⊆ n.properDivisors :=
    Finset.union_subset hA5_sub (list_tail p3 (dvd_trans ⟨p0 * p1 * p2, by ring⟩ hp0123) (by omega))
  have hA6_atMost1 : ∀ y ∈ A6, ∀ {a b : ℕ}, a ∈ [p0, p1, p2, p3] → b ∈ [p0, p1, p2, p3] →
      a ≠ b → ¬ (a ∣ y ∧ b ∣ y) := by
    have one_p : ∀ {d q a b : ℕ}, d ∈ divs1155 → q.Prime → a.Prime → b.Prime →
        1155 < a → 1155 < b → a ≠ b → ¬ (a ∣ d * q ∧ b ∣ d * q) := by
      intro d q a b hd hqp ha hb hagt hbgt hab ⟨hda, hdb⟩
      rcases ha.dvd_mul.mp hda with h | h1
      · exact not_dvd_divs1155 hagt hd h
      · rcases hb.dvd_mul.mp hdb with h2 | h3
        · exact not_dvd_divs1155 hbgt hd h2
        · have e1 : a = q := (Nat.prime_dvd_prime_iff_eq ha hqp).mp h1
          have e2 : b = q := (Nat.prime_dvd_prime_iff_eq hb hqp).mp h3
          exact hab (e1.trans e2.symm)
    have hprime_of : ∀ z ∈ [p0, p1, p2, p3], z.Prime ∧ 1155 < z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨pr0, by omega⟩
      · exact ⟨pr1, by omega⟩
      · exact ⟨pr2, by omega⟩
      · exact ⟨pr3, by omega⟩
    have h1in : (1 : ℕ) ∈ divs1155 := by decide
    intro y hy a b ha hb hab
    obtain ⟨hap, hagt⟩ := hprime_of a ha
    obtain ⟨hbp, hbgt⟩ := hprime_of b hb
    rcases Finset.mem_union.mp hy with hy5 | hy6
    · rcases Finset.mem_union.mp hy5 with hy4 | hy5'
      · rcases Finset.mem_union.mp hy4 with hy3 | hy4'
        · rcases Finset.mem_union.mp hy3 with hy2 | hy3'
          · rcases hA2_inv y hy2 with ⟨d, hd, hy_eq⟩ | hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq]
            · exact fun ⟨h1, _⟩ => not_dvd_divs1155 hagt hd h1
            · simpa using one_p h1in pr0 hap hbp hagt hbgt hab
            · simpa using one_p h1in pr1 hap hbp hagt hbgt hab
            · simpa using one_p h1in pr2 hap hbp hagt hbgt hab
            · simpa using one_p h1in pr3 hap hbp hagt hbgt hab
          · rw [List.mem_toFinset, List.mem_map] at hy3'; obtain ⟨d, hd, rfl⟩ := hy3'
            exact one_p (tail_in_divs d hd) pr0 hap hbp hagt hbgt hab
        · rw [List.mem_toFinset, List.mem_map] at hy4'; obtain ⟨d, hd, rfl⟩ := hy4'
          exact one_p (tail_in_divs d hd) pr1 hap hbp hagt hbgt hab
      · rw [List.mem_toFinset, List.mem_map] at hy5'; obtain ⟨d, hd, rfl⟩ := hy5'
        exact one_p (tail_in_divs d hd) pr2 hap hbp hagt hbgt hab
    · rw [List.mem_toFinset, List.mem_map] at hy6; obtain ⟨d, hd, rfl⟩ := hy6
      exact one_p (tail_in_divs d hd) pr3 hap hbp hagt hbgt hab
  exact ⟨A6, hA6, hA6_sub, hA6_atMost1⟩

private lemma covers_pairs_stage
    (p0 p1 p2 p3 M n hi6 : ℕ)
    (A6 : Finset ℕ) (hA6 : Covers A6 1158 hi6) (hA6_sub : A6 ⊆ n.properDivisors)
    (hA6_atMost1 : ∀ y ∈ A6, ∀ {a b : ℕ}, a ∈ [p0, p1, p2, p3] → b ∈ [p0, p1, p2, p3] →
      a ≠ b → ¬ (a ∣ y ∧ b ∣ y))
    (hhi6 : hi6 = 2301 + p0 + p1 + p2 + 1148 * p0 + 1148 * p1 + 1148 * p2 + 1148 * p3)
    (list_prop : ∀ m, m ∣ M → 0 < m → (propDivs1155.map (· * m)).toFinset ⊆ n.properDivisors)
    (hp0123 : p0 * p1 * p2 * p3 ∣ M)
    (hp0lo : 1447 ≤ p0) (hp0hi : p0 ≤ 1459) (hp01 : p0 + 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp3lo : p0 + 12 ≤ p3) (hp3hi : p3 ≤ 1905)
    (pr0 : p0.Prime) (pr1 : p1.Prime) (pr2 : p2.Prime) (pr3 : p3.Prime) :
    ∃ A8 : Finset ℕ,
      let hi8 := hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2) + 1149 * (p0 * p3) +
        1149 * (p1 * p2) + 1149 * (p1 * p3) + 1149 * (p2 * p3)
      Covers A8 1158 hi8 ∧ A8 ⊆ n.properDivisors ∧
      ∀ y ∈ A8, ∀ {a b c : ℕ}, a ∈ [p0, p1, p2, p3] → b ∈ [p0, p1, p2, p3] →
        c ∈ [p0, p1, p2, p3] → a ≠ b → a ≠ c → b ≠ c → ¬ (a ∣ y ∧ b ∣ y ∧ c ∣ y) := by
  have hi6_lb : 6670000 ≤ hi6 - 1158 + 1 := by omega
  have hpos_m : ∀ x y, 0 < x → 0 < y → 0 < x * y := fun _ _ hx hy => Nat.mul_pos hx hy
  have hp01_le : 2 * (p0 * p1) ≤ 2 * (1459 * 1905) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul hp0hi (by omega))
  set A7_1 := A6 ∪ (propDivs1155.map (· * (p0 * p1))).toFinset
  have hA7_1 : Covers A7_1 1158 (hi6 + 1149 * (p0 * p1)) :=
    covers_add_propDivs hA6 (by omega) (hpos_m p0 p1 (by omega) (by omega)) (by omega)
      (fun d hd hm => hA6_atMost1 _ hm (by simp) (by simp) (by omega)
        ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩)
  have hi7_1_lb : 2400000000 ≤ (hi6 + 1149 * (p0 * p1)) - 1158 + 1 := by
    have hmul : 1447 * 1449 ≤ p0 * p1 := Nat.mul_le_mul hp0lo (by omega)
    have hmul' : 1149 * (1447 * 1449) ≤ 1149 * (p0 * p1) := Nat.mul_le_mul_left 1149 hmul
    omega
  have hpair_le : ∀ x y, x ≤ 1905 → y ≤ 1905 → 2 * (x * y) ≤ 2 * 1905 * 1905 := fun x y hx hy => by
    calc 2 * (x * y) ≤ 2 * (1905 * 1905) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx hy)
      _ = 2 * 1905 * 1905 := by ring
  set A7_2 := A7_1 ∪ (propDivs1155.map (· * (p0 * p2))).toFinset
  have hA7_2 : Covers A7_2 1158 (hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2)) :=
    covers_add_propDivs hA7_1 (by omega) (hpos_m p0 p2 (by omega) (by omega))
      (by have := hpair_le p0 p2 (by omega) (by omega); omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm6 | hm1
        · exact hA6_atMost1 _ hm6 (by simp) (by simp) (by omega)
            ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
        · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
          exact not_dvd_pair pr2 pr0 pr1 (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  set A7_3 := A7_2 ∪ (propDivs1155.map (· * (p0 * p3))).toFinset
  have hA7_3 : Covers A7_3 1158 (hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2) + 1149 * (p0 * p3)) :=
    covers_add_propDivs hA7_2 (by omega) (hpos_m p0 p3 (by omega) (by omega))
      (by have := hpair_le p0 p3 (by omega) hp3hi; omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm2 | hm3
        · rcases Finset.mem_union.mp hm2 with hm6 | hm1
          · exact hA6_atMost1 _ hm6 (by simp) (by simp) (by omega)
              ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
          · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
            exact not_dvd_pair pr3 pr0 pr1 (by omega) (by omega) (by omega) he
              (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        · rw [List.mem_toFinset, List.mem_map] at hm3; obtain ⟨e, he, heq⟩ := hm3
          exact not_dvd_pair pr3 pr0 pr2 (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  set A7_4 := A7_3 ∪ (propDivs1155.map (· * (p1 * p2))).toFinset
  have hA7_4 : Covers A7_4 1158 (hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2) + 1149 * (p0 * p3) + 1149 * (p1 * p2)) :=
    covers_add_propDivs hA7_3 (by omega) (hpos_m p1 p2 (by omega) (by omega))
      (by have := hpair_le p1 p2 (by omega) (by omega); omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm3 | hm4
        · rcases Finset.mem_union.mp hm3 with hm2 | hm3'
          · rcases Finset.mem_union.mp hm2 with hm6 | hm1
            · exact hA6_atMost1 _ hm6 (by simp) (by simp) (by omega)
                ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
            · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
              exact not_dvd_pair pr2 pr0 pr1 (by omega) (by omega) (by omega) he
                (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
          · rw [List.mem_toFinset, List.mem_map] at hm3'; obtain ⟨e, he, heq⟩ := hm3'
            exact not_dvd_pair pr1 pr0 pr2 (by omega) (by omega) (by omega) he
              (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        · rw [List.mem_toFinset, List.mem_map] at hm4; obtain ⟨e, he, heq⟩ := hm4
          exact not_dvd_pair pr1 pr0 pr3 (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
  set A7_5 := A7_4 ∪ (propDivs1155.map (· * (p1 * p3))).toFinset
  have hA7_5 : Covers A7_5 1158 (hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2) + 1149 * (p0 * p3) + 1149 * (p1 * p2) + 1149 * (p1 * p3)) :=
    covers_add_propDivs hA7_4 (by omega) (hpos_m p1 p3 (by omega) (by omega))
      (by have := hpair_le p1 p3 (by omega) hp3hi; omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm4 | hm5
        · rcases Finset.mem_union.mp hm4 with hm3 | hm4'
          · rcases Finset.mem_union.mp hm3 with hm2 | hm3'
            · rcases Finset.mem_union.mp hm2 with hm6 | hm1
              · exact hA6_atMost1 _ hm6 (by simp) (by simp) (by omega)
                  ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
              · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
                exact not_dvd_pair pr3 pr0 pr1 (by omega) (by omega) (by omega) he
                  (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
            · rw [List.mem_toFinset, List.mem_map] at hm3'; obtain ⟨e, he, heq⟩ := hm3'
              exact not_dvd_pair pr1 pr0 pr2 (by omega) (by omega) (by omega) he
                (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
          · rw [List.mem_toFinset, List.mem_map] at hm4'; obtain ⟨e, he, heq⟩ := hm4'
            exact not_dvd_pair pr1 pr0 pr3 (by omega) (by omega) (by omega) he
              (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        · rw [List.mem_toFinset, List.mem_map] at hm5; obtain ⟨e, he, heq⟩ := hm5
          exact not_dvd_pair pr3 pr1 pr2 (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  set A8 := A7_5 ∪ (propDivs1155.map (· * (p2 * p3))).toFinset
  have hA8 : Covers A8 1158 (hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2) + 1149 * (p0 * p3) + 1149 * (p1 * p2) + 1149 * (p1 * p3) + 1149 * (p2 * p3)) :=
    covers_add_propDivs hA7_5 (by omega) (hpos_m p2 p3 (by omega) (by omega))
      (by have := hpair_le p2 p3 (by omega) hp3hi; omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm5 | hm6'
        · rcases Finset.mem_union.mp hm5 with hm4 | hm5'
          · rcases Finset.mem_union.mp hm4 with hm3 | hm4'
            · rcases Finset.mem_union.mp hm3 with hm2 | hm3'
              · rcases Finset.mem_union.mp hm2 with hm6 | hm1
                · exact hA6_atMost1 _ hm6 (by simp) (by simp) (by omega)
                    ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
                · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
                  exact not_dvd_pair pr2 pr0 pr1 (by omega) (by omega) (by omega) he
                    (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
              · rw [List.mem_toFinset, List.mem_map] at hm3'; obtain ⟨e, he, heq⟩ := hm3'
                exact not_dvd_pair pr3 pr0 pr2 (by omega) (by omega) (by omega) he
                  (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
            · rw [List.mem_toFinset, List.mem_map] at hm4'; obtain ⟨e, he, heq⟩ := hm4'
              exact not_dvd_pair pr2 pr0 pr3 (by omega) (by omega) (by omega) he
                (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
          · rw [List.mem_toFinset, List.mem_map] at hm5'; obtain ⟨e, he, heq⟩ := hm5'
            exact not_dvd_pair pr3 pr1 pr2 (by omega) (by omega) (by omega) he
              (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        · rw [List.mem_toFinset, List.mem_map] at hm6'; obtain ⟨e, he, heq⟩ := hm6'
          exact not_dvd_pair pr2 pr1 pr3 (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
  have hA7_1_sub : A7_1 ⊆ n.properDivisors :=
    Finset.union_subset hA6_sub (list_prop (p0 * p1) (dvd_trans ⟨p2 * p3, by ring⟩ hp0123) (hpos_m _ _ (by omega) (by omega)))
  have hA7_2_sub : A7_2 ⊆ n.properDivisors :=
    Finset.union_subset hA7_1_sub (list_prop (p0 * p2) (dvd_trans ⟨p1 * p3, by ring⟩ hp0123) (hpos_m _ _ (by omega) (by omega)))
  have hA7_3_sub : A7_3 ⊆ n.properDivisors :=
    Finset.union_subset hA7_2_sub (list_prop (p0 * p3) (dvd_trans ⟨p1 * p2, by ring⟩ hp0123) (hpos_m _ _ (by omega) (by omega)))
  have hA7_4_sub : A7_4 ⊆ n.properDivisors :=
    Finset.union_subset hA7_3_sub (list_prop (p1 * p2) (dvd_trans ⟨p0 * p3, by ring⟩ hp0123) (hpos_m _ _ (by omega) (by omega)))
  have hA7_5_sub : A7_5 ⊆ n.properDivisors :=
    Finset.union_subset hA7_4_sub (list_prop (p1 * p3) (dvd_trans ⟨p0 * p2, by ring⟩ hp0123) (hpos_m _ _ (by omega) (by omega)))
  have hA8_sub : A8 ⊆ n.properDivisors :=
    Finset.union_subset hA7_5_sub (list_prop (p2 * p3) (dvd_trans ⟨p0 * p1, by ring⟩ hp0123) (hpos_m _ _ (by omega) (by omega)))
  have hA8_atMost2 : ∀ y ∈ A8, ∀ {a b c : ℕ}, a ∈ [p0, p1, p2, p3] → b ∈ [p0, p1, p2, p3] →
      c ∈ [p0, p1, p2, p3] → a ≠ b → a ≠ c → b ≠ c → ¬ (a ∣ y ∧ b ∣ y ∧ c ∣ y) := by
    have hprime_of : ∀ z ∈ [p0, p1, p2, p3], z.Prime ∧ 1155 < z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨pr0, by omega⟩
      · exact ⟨pr1, by omega⟩
      · exact ⟨pr2, by omega⟩
      · exact ⟨pr3, by omega⟩
    intro y hy a b c ha hb hc hab hac hbc ⟨hda, hdb, hdc⟩
    have mem3 : ∀ {u v d : ℕ}, u.Prime → v.Prime →
        d ∈ propDivs1155 → y = d * (u * v) → False := by
      intro u v d hu hv hd heq
      subst heq
      by_cases hau : a = u ∨ a = v
      · by_cases hbu : b = u ∨ b = v
        · have hcu : c ≠ u ∧ c ≠ v := by
            rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl <;> exact ⟨by omega, by omega⟩
          obtain ⟨hcp, hcgt⟩ := hprime_of c hc
          exact not_dvd_pair hcp hu hv hcgt hcu.1 hcu.2 hd hdc
        · obtain ⟨hbp, hbgt⟩ := hprime_of b hb
          exact not_dvd_pair hbp hu hv hbgt (fun h => hbu (Or.inl h)) (fun h => hbu (Or.inr h)) hd hdb
      · obtain ⟨hap, hagt⟩ := hprime_of a ha
        exact not_dvd_pair hap hu hv hagt (fun h => hau (Or.inl h)) (fun h => hau (Or.inr h)) hd hda
    rcases Finset.mem_union.mp hy with hy75 | hy8
    · rcases Finset.mem_union.mp hy75 with hy74 | hy75'
      · rcases Finset.mem_union.mp hy74 with hy73 | hy74'
        · rcases Finset.mem_union.mp hy73 with hy72 | hy73'
          · rcases Finset.mem_union.mp hy72 with hy71 | hy72'
            · rcases Finset.mem_union.mp hy71 with hy6 | hy71'
              · exact hA6_atMost1 y hy6 ha hb hab ⟨hda, hdb⟩
              · rw [List.mem_toFinset, List.mem_map] at hy71'; obtain ⟨d, hd, heq⟩ := hy71'
                exact mem3 pr0 pr1 hd heq.symm
            · rw [List.mem_toFinset, List.mem_map] at hy72'; obtain ⟨d, hd, heq⟩ := hy72'
              exact mem3 pr0 pr2 hd heq.symm
          · rw [List.mem_toFinset, List.mem_map] at hy73'; obtain ⟨d, hd, heq⟩ := hy73'
            exact mem3 pr0 pr3 hd heq.symm
        · rw [List.mem_toFinset, List.mem_map] at hy74'; obtain ⟨d, hd, heq⟩ := hy74'
          exact mem3 pr1 pr2 hd heq.symm
      · rw [List.mem_toFinset, List.mem_map] at hy75'; obtain ⟨d, hd, heq⟩ := hy75'
        exact mem3 pr1 pr3 hd heq.symm
    · rw [List.mem_toFinset, List.mem_map] at hy8; obtain ⟨d, hd, heq⟩ := hy8
      exact mem3 pr2 pr3 hd heq.symm
  exact ⟨A8, hA8, hA8_sub, hA8_atMost2⟩

private lemma large_covers_contradiction
    (p0 p1 p2 p3 M n E : ℕ)
    (hn_eq : n = 1155 * M) (hM_gt : 1 < M)
    (hp0lo : 1447 ≤ p0) (hp0hi : p0 ≤ 1459) (hp01 : p0 + 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp3lo : p0 + 12 ≤ p3) (hp3hi : p3 ≤ 1905)
    (pr0 : p0.Prime) (pr1 : p1.Prime) (pr2 : p2.Prime) (pr3 : p3.Prime)
    (hp0123 : p0 * p1 * p2 * p3 ∣ M)
    (hE_1158 : 1158 ≤ E) (hE_ub : 1905 * E < 1149 * M)
    (hcases : M = p0 * p1 * p2 * p3 ∨ ∃ q, q ≤ 1905 ∧ M = p0 * p1 * p2 * p3 * q)
    (finish : ∀ s ⊆ n.properDivisors, ∑ x ∈ s, x = E → False) : False := by
  have mk_prop : ∀ d m, d < 1155 → d ∣ 1155 → m ∣ M → 0 < d * m → d * m ∈ n.properDivisors := by
    intro d m hdlt hddvd hm hpos
    rw [Nat.mem_properDivisors, hn_eq]
    refine ⟨mul_dvd_mul hddvd hm, ?_⟩
    obtain ⟨q, hq⟩ := hm
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq; omega
      · exact hqp
    rw [hq]
    calc d * m < 1155 * m := Nat.mul_lt_mul_of_pos_right hdlt hm0
      _ ≤ 1155 * (m * q) := Nat.mul_le_mul_left 1155 (Nat.le_mul_of_pos_right m hq0)
  have list_prop : ∀ m, m ∣ M → 0 < m → (propDivs1155.map (· * m)).toFinset ⊆ n.properDivisors := by
    intro m hm hm0 x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨hdpos, hdlt, hddvd⟩ := prop_sub_divs d hd
    exact mk_prop d m hdlt hddvd hm (Nat.mul_pos hdpos hm0)
  obtain ⟨A6, hA6, hA6_sub, hA6_atMost1⟩ :=
    covers_singles_stage p0 p1 p2 p3 M n hn_eq hM_gt hp0123 hp0lo hp0hi hp01 hp12 hp23 hp3lo hp3hi pr0 pr1 pr2 pr3
  set hi6 := 2301 + p0 + p1 + p2 + 1148 * p0 + 1148 * p1 + 1148 * p2 + 1148 * p3
  obtain ⟨A8, hA8, hA8_sub, hA8_atMost2⟩ :=
    covers_pairs_stage p0 p1 p2 p3 M n hi6 A6 hA6 hA6_sub hA6_atMost1 rfl list_prop
      hp0123 hp0lo hp0hi hp01 hp12 hp23 hp3lo hp3hi pr0 pr1 pr2 pr3
  set hi8 := hi6 + 1149 * (p0 * p1) + 1149 * (p0 * p2) + 1149 * (p0 * p3) +
    1149 * (p1 * p2) + 1149 * (p1 * p3) + 1149 * (p2 * p3)
  have hi8_lb : 6 * 1149 * (p0 * p1) ≤ hi8 - 1158 + 1 := by
    have h1 : p0 * p1 ≤ p0 * p2 := Nat.mul_le_mul_left _ (by omega)
    have h2 : p0 * p1 ≤ p0 * p3 := Nat.mul_le_mul_left _ (by omega)
    have h3 : p0 * p1 ≤ p1 * p2 := by
      calc p0 * p1 ≤ p2 * p1 := Nat.mul_le_mul_right _ (by omega)
        _ = p1 * p2 := by ring
    have h4 : p0 * p1 ≤ p1 * p3 := by
      calc p0 * p1 ≤ p3 * p1 := Nat.mul_le_mul_right _ (by omega)
        _ = p1 * p3 := by ring
    have h5 : p0 * p1 ≤ p2 * p3 := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [hi8, hi6]
    omega
  have hi8_2_lb : 2 * (p0 * p1 * p2) ≤ hi8 - 1158 + 1 := by
    have hp2_le : 2 * p2 ≤ 2 * 1905 := by omega
    have h1 : 2 * (p0 * p1 * p2) ≤ 2 * 1905 * (p0 * p1) := by
      calc 2 * (p0 * p1 * p2) = 2 * p2 * (p0 * p1) := by ring
        _ ≤ 2 * 1905 * (p0 * p1) := Nat.mul_le_mul_right _ hp2_le
    omega
  have hpos3 : ∀ x y z, 0 < x → 0 < y → 0 < z → 0 < x * y * z :=
    fun _ _ _ hx hy hz => Nat.mul_pos (Nat.mul_pos hx hy) hz
  set A9_1 := A8 ∪ (propDivs1155.map (· * (p0 * p1 * p2))).toFinset
  have hA9_1 : Covers A9_1 1158 (hi8 + 1149 * (p0 * p1 * p2)) :=
    covers_add_propDivs hA8 (by dsimp only [hi8, hi6]; omega) (hpos3 _ _ _ (by omega) (by omega) (by omega)) hi8_2_lb
      (fun d hd hm => hA8_atMost2 _ hm (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
        ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
         dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
         dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩)
  have hi9_1_lb : 2 * 1905 * 1905 * 1905 ≤ (hi8 + 1149 * (p0 * p1 * p2)) - 1158 + 1 := by
    have hstep : 1149 * (1447 * 1449 * 1451) ≤ 1149 * (p0 * p1 * p2) := by
      have hm12 : 1449 * 1451 ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
      have hm012 : 1447 * (1449 * 1451) ≤ p0 * (p1 * p2) := Nat.mul_le_mul hp0lo hm12
      calc 1149 * (1447 * 1449 * 1451) = 1149 * (1447 * (1449 * 1451)) := by ring
        _ ≤ 1149 * (p0 * (p1 * p2)) := Nat.mul_le_mul_left 1149 hm012
        _ = 1149 * (p0 * p1 * p2) := by ring
    dsimp only [hi8, hi6]
    omega
  have htriple_le : ∀ x y z, x ≤ 1905 → y ≤ 1905 → z ≤ 1905 →
      2 * (x * y * z) ≤ 2 * 1905 * 1905 * 1905 := fun x y z hx hy hz => by
    calc 2 * (x * y * z) ≤ 2 * (1905 * 1905 * 1905) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz)
      _ = 2 * 1905 * 1905 * 1905 := by ring
  set A9_2 := A9_1 ∪ (propDivs1155.map (· * (p0 * p1 * p3))).toFinset
  have hA9_2 : Covers A9_2 1158 (hi8 + 1149 * (p0 * p1 * p2) + 1149 * (p0 * p1 * p3)) :=
    covers_add_propDivs hA9_1 (by dsimp only [hi8, hi6]; omega) (hpos3 _ _ _ (by omega) (by omega) (by omega))
      (by have := htriple_le p0 p1 p3 (by omega) (by omega) hp3hi; omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm8 | hm1
        · exact hA8_atMost2 _ hm8 (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
            ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
             dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
             dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
        · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
          exact not_dvd_triple pr3 pr0 pr1 pr2 (by omega) (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  set A9_3 := A9_2 ∪ (propDivs1155.map (· * (p0 * p2 * p3))).toFinset
  have hA9_3 : Covers A9_3 1158 (hi8 + 1149 * (p0 * p1 * p2) + 1149 * (p0 * p1 * p3) + 1149 * (p0 * p2 * p3)) :=
    covers_add_propDivs hA9_2 (by dsimp only [hi8, hi6]; omega) (hpos3 _ _ _ (by omega) (by omega) (by omega))
      (by have := htriple_le p0 p2 p3 (by omega) (by omega) hp3hi; omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm2 | hm3
        · rcases Finset.mem_union.mp hm2 with hm8 | hm1
          · exact hA8_atMost2 _ hm8 (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
              ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
               dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
               dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
          · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
            exact not_dvd_triple pr3 pr0 pr1 pr2 (by omega) (by omega) (by omega) (by omega) he
              (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        · rw [List.mem_toFinset, List.mem_map] at hm3; obtain ⟨e, he, heq⟩ := hm3
          exact not_dvd_triple pr2 pr0 pr1 pr3 (by omega) (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
  set A9 := A9_3 ∪ (propDivs1155.map (· * (p1 * p2 * p3))).toFinset
  set hi9 := hi8 + 1149 * (p0 * p1 * p2) + 1149 * (p0 * p1 * p3) + 1149 * (p0 * p2 * p3) + 1149 * (p1 * p2 * p3)
  have hA9 : Covers A9 1158 hi9 :=
    covers_add_propDivs hA9_3 (by dsimp only [hi8, hi6]; omega) (hpos3 _ _ _ (by omega) (by omega) (by omega))
      (by have := htriple_le p1 p2 p3 (by omega) (by omega) hp3hi; omega)
      (fun d hd hm => by
        rcases Finset.mem_union.mp hm with hm3 | hm4
        · rcases Finset.mem_union.mp hm3 with hm2 | hm3'
          · rcases Finset.mem_union.mp hm2 with hm8 | hm1
            · exact hA8_atMost2 _ hm8 (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
                ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
                 dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
                 dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
            · rw [List.mem_toFinset, List.mem_map] at hm1; obtain ⟨e, he, heq⟩ := hm1
              exact not_dvd_triple pr3 pr0 pr1 pr2 (by omega) (by omega) (by omega) (by omega) he
                (heq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
          · rw [List.mem_toFinset, List.mem_map] at hm3'; obtain ⟨e, he, heq⟩ := hm3'
            exact not_dvd_triple pr2 pr0 pr1 pr3 (by omega) (by omega) (by omega) (by omega) he
              (heq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        · rw [List.mem_toFinset, List.mem_map] at hm4; obtain ⟨e, he, heq⟩ := hm4
          exact not_dvd_triple pr1 pr0 pr2 pr3 (by omega) (by omega) (by omega) (by omega) he
            (heq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
  have hi9_lb : 4 * 1149 * (p0 * p1 * p2) ≤ hi9 - 1158 + 1 := by
    have t1 : p0 * p1 * p2 ≤ p0 * p1 * p3 := Nat.mul_le_mul_left _ (by omega)
    have t2 : p0 * p1 * p2 ≤ p0 * p2 * p3 := by
      have : p1 ≤ p3 := by omega
      calc p0 * p1 * p2 = p0 * p2 * p1 := by ring
        _ ≤ p0 * p2 * p3 := Nat.mul_le_mul_left _ this
    have t3 : p0 * p1 * p2 ≤ p1 * p2 * p3 := by
      have : p0 ≤ p3 := by omega
      calc p0 * p1 * p2 = p1 * p2 * p0 := by ring
        _ ≤ p1 * p2 * p3 := Nat.mul_le_mul_left _ this
    dsimp only [hi9, hi8, hi6]
    omega
  have hA9_1_sub : A9_1 ⊆ n.properDivisors :=
    Finset.union_subset hA8_sub (list_prop (p0 * p1 * p2) (dvd_trans ⟨p3, by ring⟩ hp0123) (hpos3 _ _ _ (by omega) (by omega) (by omega)))
  have hA9_2_sub : A9_2 ⊆ n.properDivisors :=
    Finset.union_subset hA9_1_sub (list_prop (p0 * p1 * p3) (dvd_trans ⟨p2, by ring⟩ hp0123) (hpos3 _ _ _ (by omega) (by omega) (by omega)))
  have hA9_3_sub : A9_3 ⊆ n.properDivisors :=
    Finset.union_subset hA9_2_sub (list_prop (p0 * p2 * p3) (dvd_trans ⟨p1, by ring⟩ hp0123) (hpos3 _ _ _ (by omega) (by omega) (by omega)))
  have hA9_sub : A9 ⊆ n.properDivisors :=
    Finset.union_subset hA9_3_sub (list_prop (p1 * p2 * p3) (dvd_trans ⟨p0, by ring⟩ hp0123) (hpos3 _ _ _ (by omega) (by omega) (by omega)))
  rcases hcases with hM_eq | ⟨q, hq_le, hM_eq⟩
  · have hE_le_hi9 : E ≤ hi9 := by
      have h1 : 1905 * E < 1149 * (p0 * p1 * p2 * p3) := by rwa [hM_eq] at hE_ub
      have h2 : 1149 * (p0 * p1 * p2 * p3) ≤ 1905 * (1149 * (p0 * p1 * p2)) := by
        calc 1149 * (p0 * p1 * p2 * p3) = p3 * (1149 * (p0 * p1 * p2)) := by ring
          _ ≤ 1905 * (1149 * (p0 * p1 * p2)) := Nat.mul_le_mul_right _ hp3hi
      have h3 : 1149 * (p0 * p1 * p2) ≤ hi9 := by omega
      have h4 : 1905 * E < 1905 * hi9 :=
        lt_of_lt_of_le h1 (le_trans h2 (Nat.mul_le_mul_left 1905 h3))
      exact (Nat.lt_of_mul_lt_mul_left h4).le
    obtain ⟨s, hs, hsum⟩ := hA9 E hE_1158 hE_le_hi9
    exact finish s (Finset.Subset.trans hs hA9_sub) hsum
  · have hstep10 : 2 * (p0 * p1 * p2 * p3) ≤ hi9 - 1158 + 1 := by
      have h1 : 2 * (p0 * p1 * p2 * p3) ≤ 2 * 1905 * (p0 * p1 * p2) := by
        calc 2 * (p0 * p1 * p2 * p3) = 2 * p3 * (p0 * p1 * p2) := by ring
          _ ≤ 2 * 1905 * (p0 * p1 * p2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp3hi)
      omega
    have hdisj10 : ∀ d ∈ propDivs1155, d * (p0 * p1 * p2 * p3) ∉ A9 := by
      intro d hd hm
      have ha : p0 ∣ d * (p0 * p1 * p2 * p3) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p0 p1) p2) p3) d
      have hb : p1 ∣ d * (p0 * p1 * p2 * p3) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
      have hc : p2 ∣ d * (p0 * p1 * p2 * p3) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      have hd3 : p3 ∣ d * (p0 * p1 * p2 * p3) :=
        dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      rcases Finset.mem_union.mp hm with hm3 | hm4
      · rcases Finset.mem_union.mp hm3 with hm2 | hm3'
        · rcases Finset.mem_union.mp hm2 with hm1 | hm2'
          · rcases Finset.mem_union.mp hm1 with hm8 | hm1'
            · exact hA8_atMost2 _ hm8 (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) ⟨ha, hb, hc⟩
            · rw [List.mem_toFinset, List.mem_map] at hm1'; obtain ⟨e, he, heq⟩ := hm1'
              exact not_dvd_triple pr3 pr0 pr1 pr2 (by omega) (by omega) (by omega) (by omega) he (heq ▸ hd3)
          · rw [List.mem_toFinset, List.mem_map] at hm2'; obtain ⟨e, he, heq⟩ := hm2'
            exact not_dvd_triple pr2 pr0 pr1 pr3 (by omega) (by omega) (by omega) (by omega) he (heq ▸ hc)
        · rw [List.mem_toFinset, List.mem_map] at hm3'; obtain ⟨e, he, heq⟩ := hm3'
          exact not_dvd_triple pr1 pr0 pr2 pr3 (by omega) (by omega) (by omega) (by omega) he (heq ▸ hb)
      · rw [List.mem_toFinset, List.mem_map] at hm4; obtain ⟨e, he, heq⟩ := hm4
        exact not_dvd_triple pr0 pr1 pr2 pr3 (by omega) (by omega) (by omega) (by omega) he (heq ▸ ha)
    have hpos4 : 0 < p0 * p1 * p2 * p3 := Nat.mul_pos (hpos3 _ _ _ (by omega) (by omega) (by omega)) (by omega)
    set A10 := A9 ∪ (propDivs1155.map (· * (p0 * p1 * p2 * p3))).toFinset
    have hA10 : Covers A10 1158 (hi9 + 1149 * (p0 * p1 * p2 * p3)) :=
      covers_add_propDivs hA9 (by dsimp only [hi9, hi8, hi6]; omega) hpos4 hstep10 hdisj10
    have hE_le_hi10 : E ≤ hi9 + 1149 * (p0 * p1 * p2 * p3) := by
      have h1 : 1905 * E < 1149 * (p0 * p1 * p2 * p3 * q) := by rwa [hM_eq] at hE_ub
      have h2 : 1149 * (p0 * p1 * p2 * p3 * q) ≤ 1905 * (1149 * (p0 * p1 * p2 * p3)) := by
        calc 1149 * (p0 * p1 * p2 * p3 * q) = q * (1149 * (p0 * p1 * p2 * p3)) := by ring
          _ ≤ 1905 * (1149 * (p0 * p1 * p2 * p3)) := Nat.mul_le_mul_right _ hq_le
      have h3 : 1149 * (p0 * p1 * p2 * p3) ≤ hi9 + 1149 * (p0 * p1 * p2 * p3) := Nat.le_add_left _ _
      have h4 : 1905 * E < 1905 * (hi9 + 1149 * (p0 * p1 * p2 * p3)) :=
        lt_of_lt_of_le h1 (le_trans h2 (Nat.mul_le_mul_left 1905 h3))
      exact (Nat.lt_of_mul_lt_mul_left h4).le
    have hA10_sub : A10 ⊆ n.properDivisors :=
      Finset.union_subset hA9_sub (list_prop (p0 * p1 * p2 * p3) hp0123 hpos4)
    obtain ⟨s, hs, hsum⟩ := hA10 E hE_1158 hE_le_hi10
    exact finish s (Finset.Subset.trans hs hA10_sub) hsum

private lemma prove_generic (p0 nxt : ℕ)
    (hp0lo : 1447 ≤ p0) (hp0hi : p0 ≤ 1459) (hp0_odd : Odd p0)
    (hp3_step : ∀ p1 p2 p3, p1.Prime → p2.Prime → p3.Prime → nxt ≤ p1 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p0 + 12 ≤ p3) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (p0, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) nxt) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hw _
  obtain ⟨e0, he0, hxs_eq⟩ := xs_eq_of p0 hxs
  obtain ⟨p1, e1, p2, e2, p3, e3, hys_eq⟩ := ys_eq hlen
  have hsig := sigma_prod_eq hpr hpw
  rw [hys_eq] at hys
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, pr1, odd1, he1, hp2_lo, _, pr2, odd2, he2,
    hp3_lo, _, pr3, odd3, he3, _⟩
  have hpr_all := hpr
  rw [hxs_eq, hys_eq] at hpr_all
  have pr0 : p0.Prime := hpr_all (p0, e0) (by simp)
  have hpw_all := hpw
  rw [hxs_eq, hys_eq] at hpw_all
  have hp01_lt : p0 < p1 := by
    simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hpw_all
    exact hpw_all.2.2.2.2.1 (p1, e1) (Or.inl rfl)
  have hp01 : p0 + 2 ≤ p1 := by
    obtain ⟨k0, hk0⟩ := hp0_odd
    obtain ⟨k1, hk1⟩ := odd1
    omega
  have hp12 : p1 + 2 ≤ p2 := hp2_lo
  have hp23 : p2 + 2 ≤ p3 := hp3_lo
  have hp3_12 : p0 + 12 ≤ p3 := hp3_step p1 p2 p3 pr1 pr2 pr3 hp1_lo hp2_lo hp3_lo
  have hp0_ge : 1447 ≤ p0 := hp0lo
  have hp1_ge : 1449 ≤ p1 := by omega
  have hp2_ge : 1451 ≤ p2 := by omega
  have hp3_ge : 1453 ≤ p3 := by omega
  have hs3 : sigma 1 (3 ^ 1) = 4 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; norm_num [sum_range_succ, sum_range_zero]
  have hs5 : sigma 1 (5 ^ 1) = 6 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; norm_num [sum_range_succ, sum_range_zero]
  have hs7 : sigma 1 (7 ^ 1) = 8 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]; norm_num [sum_range_succ, sum_range_zero]
  have hs11 : sigma 1 (11 ^ 1) = 12 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]; norm_num [sum_range_succ, sum_range_zero]
  set M := p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * p3 ^ e3))
  set S := sigma 1 (p0 ^ e0) * (sigma 1 (p1 ^ e1) * (sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3)))
  have hn_eq : n = 1155 * M := by
    dsimp only [n]
    rw [hxs_eq, hys_eq]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  have hsig_eq : sigma 1 n = 2304 * S := by
    dsimp only [n]
    rw [hsig, hxs_eq, hys_eq]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hs3, hs5, hs7, hs11]
    ring
  have hAb : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  have hMpos : 0 < M := Nat.mul_pos (pow_pos (by omega) _)
    (Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)))
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos (by decide) hMpos
  have l0 := sigma_step_lt (e := e0) (by decide : 2 ≤ 1447) hp0_ge pr0
  have l1 := sigma_step_lt (e := e1) (by decide : 2 ≤ 1449) hp1_ge pr1
  have l2 := sigma_step_lt (e := e2) (by decide : 2 ≤ 1451) hp2_ge pr2
  have l3_self := sigma_step_lt (e := e3) (by have := pr3.two_le; omega) le_rfl pr3
  have l3_1453 := sigma_step_lt (e := e3) (by decide : 2 ≤ 1453) hp3_ge pr3
  have hS_ub_self : 1446 * 1448 * 1450 * (p3 - 1) * S < 1447 * 1449 * 1451 * p3 * M := by
    have lm := mul_lt_mul_nat l0 (mul_lt_mul_nat l1 (mul_lt_mul_nat l2 l3_self))
    calc 1446 * 1448 * 1450 * (p3 - 1) * S
        = (1447 - 1) * sigma 1 (p0 ^ e0) * ((1449 - 1) * sigma 1 (p1 ^ e1) *
            ((1451 - 1) * sigma 1 (p2 ^ e2) * ((p3 - 1) * sigma 1 (p3 ^ e3)))) := by ring
      _ < 1447 * p0 ^ e0 * (1449 * p1 ^ e1 * (1451 * p2 ^ e2 * (p3 * p3 ^ e3))) := lm
      _ = 1447 * 1449 * 1451 * p3 * M := by ring
  have hp3_le : p3 ≤ 1905 := by
    have hA : 2 * 1155 * (1446 * 1448 * 1450 * (p3 - 1)) * M <
        2304 * (1446 * 1448 * 1450 * (p3 - 1)) * S := by
      have h2n : 2 * (1155 * M) < 2304 * S := by rw [← hn_eq, ← hsig_eq]; exact hAb
      have hp3_sub_pos : 0 < p3 - 1 := by omega
      have hpos : 0 < 1446 * 1448 * 1450 * (p3 - 1) := Nat.mul_pos (by decide) hp3_sub_pos
      calc 2 * 1155 * (1446 * 1448 * 1450 * (p3 - 1)) * M
          = (1446 * 1448 * 1450 * (p3 - 1)) * (2 * (1155 * M)) := by ring
        _ < (1446 * 1448 * 1450 * (p3 - 1)) * (2304 * S) := Nat.mul_lt_mul_of_pos_left h2n hpos
        _ = 2304 * (1446 * 1448 * 1450 * (p3 - 1)) * S := by ring
    have hB : 2304 * (1446 * 1448 * 1450 * (p3 - 1)) * S <
        2304 * (1447 * 1449 * 1451 * p3) * M := by
      calc 2304 * (1446 * 1448 * 1450 * (p3 - 1)) * S
          = 2304 * (1446 * 1448 * 1450 * (p3 - 1) * S) := by ring
        _ < 2304 * (1447 * 1449 * 1451 * p3 * M) := Nat.mul_lt_mul_of_pos_left hS_ub_self (by decide)
        _ = 2304 * (1447 * 1449 * 1451 * p3) * M := by ring
    have hC := Nat.lt_of_mul_lt_mul_right (hA.trans hB)
    omega
  have hS_ub_1453 : 1446 * 1448 * 1450 * 1452 * S < 1447 * 1449 * 1451 * 1453 * M := by
    have lm := mul_lt_mul_nat l0 (mul_lt_mul_nat l1 (mul_lt_mul_nat l2 l3_1453))
    calc 1446 * 1448 * 1450 * 1452 * S
        = (1447 - 1) * sigma 1 (p0 ^ e0) * ((1449 - 1) * sigma 1 (p1 ^ e1) *
            ((1451 - 1) * sigma 1 (p2 ^ e2) * ((1453 - 1) * sigma 1 (p3 ^ e3)))) := by ring
      _ < 1447 * p0 ^ e0 * (1449 * p1 ^ e1 * (1451 * p2 ^ e2 * (1453 * p3 ^ e3))) := lm
      _ = 1447 * 1449 * 1451 * 1453 * M := by ring
  set E := sigma 1 n - 2 * n
  have hE_def : sigma 1 n = 2 * n + E := by omega
  have hE_ub : 1905 * E < 1149 * M := by
    have h1 : 1446 * 1448 * 1450 * 1452 * (2310 * M + E) =
        2304 * (1446 * 1448 * 1450 * 1452 * S) := by
      have : 2310 * M + E = 2304 * S := by rw [← hsig_eq, hE_def, hn_eq]; ring
      rw [this]; ring
    have h2 : 2304 * (1446 * 1448 * 1450 * 1452 * S) <
        2304 * (1447 * 1449 * 1451 * 1453) * M := by
      calc 2304 * (1446 * 1448 * 1450 * 1452 * S)
          < 2304 * (1447 * 1449 * 1451 * 1453 * M) := Nat.mul_lt_mul_of_pos_left hS_ub_1453 (by decide)
        _ = 2304 * (1447 * 1449 * 1451 * 1453) * M := by ring
    nlinarith only [h1, h2]
  have hM_odd : Odd M := (hp0_odd.pow).mul ((odd1.pow).mul ((odd2.pow).mul odd3.pow))
  have hE_mod : E % 12 = 6 := by
    obtain ⟨k, hk⟩ := hM_odd
    have hs12 : sigma 1 n = 12 * (192 * S) := by rw [hsig_eq]; ring
    have hn12 : 2 * n = 12 * (192 * (2 * k + 1) + k) + 6 := by
      rw [hn_eq, hk]; ring
    omega
  have finish : ∀ s ⊆ n.properDivisors, ∑ x ∈ s, x = E → False := by
    intro s hs hsum
    apply hw.2
    refine ⟨hn_pos, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have hdisj : Disjoint (n.properDivisors \ s) s := disjoint_sdiff_self_left
    have hunion : (n.properDivisors \ s) ∪ s = n.properDivisors := Finset.sdiff_union_of_subset hs
    have hsplit : ∑ x ∈ (n.properDivisors \ s), x + ∑ x ∈ s, x = ∑ x ∈ n.properDivisors, x := by
      rw [← Finset.sum_union hdisj, hunion]
    have hsig_prop : ∑ x ∈ n.properDivisors, x + n = sigma 1 n := by
      have hn_not : n ∉ n.properDivisors := fun h => (lt_irrefl n) (Nat.mem_properDivisors.mp h).2
      rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn_pos.ne',
        Finset.sum_insert hn_not]
      ring
    omega
  have hM_gt : 1 < M := by
    have hp0pow : p0 ≤ p0 ^ e0 := Nat.le_self_pow (by omega) p0
    have h1 : 0 < p1 ^ e1 * (p2 ^ e2 * p3 ^ e3) :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
    exact lt_of_lt_of_le (by omega : 1 < p0) (le_trans hp0pow (Nat.le_mul_of_pos_right _ h1))
  by_cases hE_small : E ≤ 2304
  · obtain ⟨s, hs, hsum⟩ := covers_1155_mod12 E hE_small hE_mod
    have hs' : s ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨hdle, hddvd⟩ := divs_sub_1155 d (by simpa using hs hd)
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hddvd ⟨M, hn_eq⟩, ?_⟩
      rw [hn_eq]
      calc d ≤ 1155 := hdle
        _ = 1155 * 1 := (mul_one 1155).symm
        _ < 1155 * M := Nat.mul_lt_mul_of_pos_left hM_gt (by decide)
    exact finish s hs' hsum
  have hE_1158 : 1158 ≤ E := by omega
  have hp0123 : p0 * p1 * p2 * p3 ∣ M := by
    have d0 : p0 ∣ p0 ^ e0 := dvd_pow_self p0 (by omega)
    have d1 : p1 ∣ p1 ^ e1 := dvd_pow_self p1 (by omega)
    have d2 : p2 ∣ p2 ^ e2 := dvd_pow_self p2 (by omega)
    have d3 : p3 ∣ p3 ^ e3 := dvd_pow_self p3 (by omega)
    calc p0 * p1 * p2 * p3 = p0 * (p1 * (p2 * p3)) := by ring
      _ ∣ M := mul_dvd_mul d0 (mul_dvd_mul d1 (mul_dvd_mul d2 d3))
  have hsum_exp : e0 + e1 + e2 + e3 ≤ 5 := by
    by_contra! h
    have hexp : 1447 ^ 6 ≤ M := by
      have hpow : 1447 ^ 6 ≤ 1447 ^ (e0 + e1 + e2 + e3) := Nat.pow_le_pow_right (by omega) h
      have h0 : 1447 ^ e0 ≤ p0 ^ e0 := Nat.pow_le_pow_left hp0lo e0
      have h1 : 1447 ^ e1 ≤ p1 ^ e1 := Nat.pow_le_pow_left (by omega) e1
      have h2 : 1447 ^ e2 ≤ p2 ^ e2 := Nat.pow_le_pow_left (by omega) e2
      have h3 : 1447 ^ e3 ≤ p3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
      calc 1447 ^ 6 ≤ 1447 ^ (e0 + e1 + e2 + e3) := hpow
        _ = 1447 ^ e0 * (1447 ^ e1 * (1447 ^ e2 * 1447 ^ e3)) := by ring
        _ ≤ p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * p3 ^ e3)) :=
            Nat.mul_le_mul h0 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3))
    have hbig : 10 ^ 21 < 1155 * 1447 ^ 6 := by norm_num
    rw [hn_eq] at hlt
    have h1155 : 1155 * 1447 ^ 6 ≤ 1155 * M := Nat.mul_le_mul_left 1155 hexp
    exact absurd (lt_of_lt_of_le hbig (le_trans h1155 hlt.le)) (lt_irrefl _)
  have hcases : (M = p0 * p1 * p2 * p3) ∨
      (∃ q, q ≤ 1905 ∧ M = p0 * p1 * p2 * p3 * q) := by
    have hlo : 4 ≤ e0 + e1 + e2 + e3 := by omega
    by_cases h4 : e0 + e1 + e2 + e3 = 4
    · have : e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inl (by dsimp only [M]; ring)
    · have h5 : e0 + e1 + e2 + e3 = 5 := by omega
      refine Or.inr ?_
      have hor : (e0 = 2 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1) ∨
          (e0 = 1 ∧ e1 = 2 ∧ e2 = 1 ∧ e3 = 1) ∨
          (e0 = 1 ∧ e1 = 1 ∧ e2 = 2 ∧ e3 = 1) ∨
          (e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 2) := by omega
      rcases hor with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨p0, by omega, by dsimp only [M]; ring⟩
      · exact ⟨p1, by omega, by dsimp only [M]; ring⟩
      · exact ⟨p2, by omega, by dsimp only [M]; ring⟩
      · exact ⟨p3, by omega, by dsimp only [M]; ring⟩
  exact large_covers_contradiction p0 p1 p2 p3 M n E hn_eq hM_gt hp0lo hp0hi hp01 hp12 hp23
    hp3_12 hp3_le pr0 pr1 pr2 pr3 hp0123 hE_1158 hE_ub hcases finish

theorem h2Proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2 := by
  refine prove_generic 1451 1453 (by decide) (by decide) (by decide) ?_
  intro p1 p2 p3 pr1 pr2 pr3 hp1 hp2 hp3
  by_contra! h
  have hc : ∀ i : Fin 12, (1451 + i.val).Prime →
      1451 + i.val = 1451 ∨ 1451 + i.val = 1453 ∨ 1451 + i.val = 1459 := by decide +kernel
  have hm1 : p1 = 1451 ∨ p1 = 1453 ∨ p1 = 1459 := by
    have hidx : p1 - 1451 < 12 := by omega
    have hv : 1451 + (p1 - 1451) = p1 := by omega
    simpa only [hv] using hc ⟨p1 - 1451, hidx⟩ (hv.symm ▸ pr1)
  have hm2 : p2 = 1451 ∨ p2 = 1453 ∨ p2 = 1459 := by
    have hidx : p2 - 1451 < 12 := by omega
    have hv : 1451 + (p2 - 1451) = p2 := by omega
    simpa only [hv] using hc ⟨p2 - 1451, hidx⟩ (hv.symm ▸ pr2)
  have hm3 : p3 = 1451 ∨ p3 = 1453 ∨ p3 = 1459 := by
    have hidx : p3 - 1451 < 12 := by omega
    have hv : 1451 + (p3 - 1451) = p3 := by omega
    simpa only [hv] using hc ⟨p3 - 1451, hidx⟩ (hv.symm ▸ pr3)
  omega

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2Proof.h2Proof
