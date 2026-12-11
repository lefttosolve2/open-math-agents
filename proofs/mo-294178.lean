import OMAStatements.S_mo_294178
import Mathlib.Tactic

namespace OMA.P_mo_294178

open OMA.S_mo_294178 Filter Finset
open scoped Topology

private lemma getLsbD_pack (w : ℕ) (f : Fin w → Bool) (i : ℕ) :
    (pack w f).getLsbD i = if h : i < w then f ⟨i, h⟩ else false := by
  unfold pack
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < w
  · simp [h, List.getD_eq_getElem?_getD]
  · simp only [h, ↓reduceDIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [List.length_ofFn]; exact Nat.le_of_not_lt h : (List.ofFn f).length ≤ i),
      Option.getD_none]

private lemma getLsbD_validMask (m w k i : ℕ) :
    (validMask m w k).getLsbD i = true ↔ i < w ∧ k * w + i < m := by
  unfold validMask
  rw [getLsbD_pack]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma getLsbD_columnMask {m n : ℕ} (M : Fin m → Fin n → Bool) (w : ℕ)
    (j : Fin n) (b : Bool) (k i : ℕ) :
    (columnMask M w j b k).getLsbD i = true ↔
      ∃ h : i < w ∧ k * w + i < m, M ⟨k * w + i, h.2⟩ j = b := by
  unfold columnMask
  rw [getLsbD_pack]
  by_cases h1 : i < w
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k * w + i < m
    · simp [h2]
    · simp [h2]
  · simp [h1]

private lemma getLsbD_queryMask {m n : ℕ} (M : Fin m → Fin n → Bool) (w k i : ℕ)
    (Q : List (Fin n × Bool)) :
    (queryMask M w k Q).getLsbD i = true ↔
      ∃ h : i < w ∧ k * w + i < m, agrees M Q ⟨k * w + i, h.2⟩ := by
  induction Q with
  | nil =>
    simp [queryMask, getLsbD_validMask, agrees]
  | cons p Q' ih =>
    change (columnMask M w p.1 p.2 k &&& queryMask M w k Q').getLsbD i = true ↔ _
    rw [BitVec.getLsbD_and, Bool.and_eq_true, getLsbD_columnMask, ih]
    constructor
    · rintro ⟨⟨h, hp⟩, ⟨_, hQ⟩⟩
      refine ⟨h, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp
      · exact hQ q hq'
    · rintro ⟨h, hall⟩
      exact ⟨⟨h, hall p List.mem_cons_self⟩, ⟨h, fun q hq => hall q (List.mem_cons_of_mem p hq)⟩⟩

private lemma firstLive_eq_some {w : ℕ} {bits : ℕ → BitVec w} {ks : List ℕ}
    {k : ℕ} {word : BitVec w} (h : firstLive bits ks = some (k, word)) :
    k ∈ ks ∧ word = bits k ∧ word ≠ 0 := by
  induction ks with
  | nil => simp [firstLive] at h
  | cons a as ih =>
    simp only [firstLive] at h
    split_ifs at h with h0
    · obtain ⟨hk, hw, hne⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hk, hw, hne⟩
    · injection h with hpair
      injection hpair with h1 h2
      subst h1; subst h2
      exact ⟨List.mem_cons_self, rfl, h0⟩

private lemma firstLive_isSome {w : ℕ} {bits : ℕ → BitVec w} {ks : List ℕ} :
    (firstLive bits ks).isSome = true ↔ ∃ k ∈ ks, bits k ≠ 0 := by
  induction ks with
  | nil => simp [firstLive]
  | cons a as ih =>
    simp only [firstLive]
    split_ifs with h0
    · rw [ih]
      constructor
      · rintro ⟨k, hk, hne⟩; exact ⟨k, List.mem_cons_of_mem a hk, hne⟩
      · rintro ⟨k, hk, hne⟩
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact absurd h0 hne
        · exact ⟨k, hk', hne⟩
    · simp only [Option.isSome_some, true_iff]
      exact ⟨a, List.mem_cons_self, h0⟩

private lemma bitvec_ne_zero_iff {w : ℕ} (v : BitVec w) :
    v ≠ 0 ↔ ∃ i < w, v.getLsbD i = true := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show (0 : BitVec w).getLsbD i = false from BitVec.getLsbD_zero]
    cases h : v.getLsbD i
    · rfl
    · exact absurd h (hall i hi)
  · rintro ⟨i, _, hi⟩ h0
    rw [h0, show (0 : BitVec w).getLsbD i = false from BitVec.getLsbD_zero] at hi
    exact Bool.false_ne_true hi

private lemma part1 (m n : ℕ) (M : Fin m → Fin n → Bool) (w : ℕ) (Q : List (Fin n × Bool))
    (hw : 0 < w) :
    (∀ r, findRow M w Q = some r → ∃ h : r < m, agrees M Q ⟨r, h⟩) ∧
    ((findRow M w Q).isSome = true ↔ ∃ r : Fin m, agrees M Q r) := by
  have hsound : ∀ r, findRow M w Q = some r → ∃ h : r < m, agrees M Q ⟨r, h⟩ := by
    intro r hr
    unfold findRow at hr
    rw [Option.bind_eq_some_iff] at hr
    rcases hr with ⟨⟨k, word⟩, hfl, hmap⟩
    obtain ⟨_, rfl, _⟩ := firstLive_eq_some hfl
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨i, hfind, rfl⟩
    have hbit : (queryMask M w k Q).getLsbD i = true := List.find?_some hfind
    obtain ⟨⟨_, hlt⟩, hag⟩ := (getLsbD_queryMask M w k i Q).mp hbit
    exact ⟨hlt, hag⟩
  refine ⟨hsound, ?_⟩
  constructor
  · intro his
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨h, hag⟩ := hsound r hr
    exact ⟨⟨r, h⟩, hag⟩
  · rintro ⟨⟨r, hr⟩, hag⟩
    have hk_lt : r / w < blockCount m w := by
      unfold blockCount
      have h1 : r ≤ m - 1 := Nat.le_sub_one_of_lt hr
      have h2 : r / w ≤ (m - 1) / w := Nat.div_le_div_right h1
      omega
    have hne : queryMask M w (r / w) Q ≠ 0 := by
      rw [bitvec_ne_zero_iff]
      refine ⟨r % w, Nat.mod_lt r hw, ?_⟩
      rw [getLsbD_queryMask]
      have hdiv : r / w * w + r % w = r := by
        rw [mul_comm]; exact Nat.div_add_mod r w
      refine ⟨⟨Nat.mod_lt r hw, by omega⟩, ?_⟩
      convert hag using 1
      ext; exact hdiv
    have hfl_some : (firstLive (fun k => queryMask M w k Q) (List.range (blockCount m w))).isSome = true := by
      rw [firstLive_isSome]
      exact ⟨r / w, List.mem_range.mpr hk_lt, hne⟩
    obtain ⟨⟨k, word⟩, hfl⟩ := Option.isSome_iff_exists.mp hfl_some
    obtain ⟨_, _, hne_w⟩ := firstLive_eq_some hfl
    obtain ⟨i, hiw, hibit⟩ := (bitvec_ne_zero_iff word).mp hne_w
    have hfind_some : ((List.range w).find? word.getLsbD).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨i, List.mem_range.mpr hiw, hibit⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hfind_some
    unfold findRow
    rw [hfl]
    simp [hj]

private lemma part2 (m w s : ℕ) (hw : 0 < w) (hwm : w ≤ m) (hs : 0 < s) :
    2 * blockCount m w * w ≤ 4 * m ∧
    (wordWork m w s : ℝ) / ((m : ℝ) * s) ≤ 4 / (w : ℝ) + 5 / (m : ℝ) + 1 / (s : ℝ) := by
  have hBw : blockCount m w * w ≤ m + w := by
    unfold blockCount
    have h1 : (m - 1) / w * w ≤ m - 1 := Nat.div_mul_le_self (m - 1) w
    calc ((m - 1) / w + 1) * w = (m - 1) / w * w + w := by ring
      _ ≤ (m - 1) + w := by omega
      _ ≤ m + w := by omega
  have h4m : 2 * blockCount m w * w ≤ 4 * m := by
    calc 2 * blockCount m w * w = 2 * (blockCount m w * w) := by ring
      _ ≤ 2 * (m + w) := Nat.mul_le_mul_left 2 hBw
      _ ≤ 4 * m := by omega
  refine ⟨h4m, ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hw hwm)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hBw_r : (blockCount m w : ℝ) * (w : ℝ) ≤ (m : ℝ) + (w : ℝ) := by exact_mod_cast hBw
  have hwm_r : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hwm
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnat : (wordWork m w s : ℝ) * (w : ℝ) ≤
      4 * (s : ℝ) * (m : ℝ) + 5 * (s : ℝ) * (w : ℝ) + (m : ℝ) * (w : ℝ) := by
    unfold wordWork
    push_cast
    nlinarith
  rw [div_le_iff₀ (mul_pos hm_pos hs_pos)]
  have hdiv : (4 / (w : ℝ) + 5 / (m : ℝ) + 1 / (s : ℝ)) * ((m : ℝ) * (s : ℝ)) * (w : ℝ) =
      4 * (s : ℝ) * (m : ℝ) + 5 * (s : ℝ) * (w : ℝ) + (m : ℝ) * (w : ℝ) := by
    field_simp
  nlinarith

private lemma part3 (m n s : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto s atTop atTop) :
    Tendsto (fun k => (wordWork (m k) (chosenWidth (m k) (n k)) (s k) : ℝ) /
      ((m k : ℝ) * (s k : ℝ))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k => 1 + (n k).log2) atTop atTop := by
    rw [tendsto_atTop_atTop] at hn ⊢
    intro b
    obtain ⟨N, hN⟩ := hn (2 ^ b)
    refine ⟨N, fun k hk => ?_⟩
    have hnk_ne : n k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos b) (hN k hk))
    have h1 : b ≤ (n k).log2 := (Nat.le_log2 hnk_ne).mpr (hN k hk)
    omega
  have hcw : Tendsto (fun k => chosenWidth (m k) (n k)) atTop atTop := by
    rw [tendsto_atTop_atTop] at hm hlog ⊢
    intro b
    obtain ⟨N1, hN1⟩ := hm b
    obtain ⟨N2, hN2⟩ := hlog b
    refine ⟨max N1 N2, fun k hk => le_min (hN1 k (le_of_max_le_left hk)) (hN2 k (le_of_max_le_right hk))⟩
  have hnat_inv : ∀ (f : ℕ → ℕ), Tendsto f atTop atTop →
      Tendsto (fun k => (1 : ℝ) / (f k : ℝ)) atTop (𝓝 0) := by
    intro f hf
    have hfR : Tendsto (fun k => (f k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hf
    have hinv : Tendsto (fun k => ((f k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hfR
    simpa [one_div] using hinv
  have h4 : Tendsto (fun k => (4 : ℝ) / (chosenWidth (m k) (n k) : ℝ)) atTop (𝓝 0) := by
    have := (hnat_inv _ hcw).const_mul 4
    simpa [div_eq_mul_inv] using this
  have h5 : Tendsto (fun k => (5 : ℝ) / (m k : ℝ)) atTop (𝓝 0) := by
    have := (hnat_inv _ hm).const_mul 5
    simpa [div_eq_mul_inv] using this
  have h1 : Tendsto (fun k => (1 : ℝ) / (s k : ℝ)) atTop (𝓝 0) := hnat_inv _ hs
  have hsum : Tendsto (fun k => 4 / (chosenWidth (m k) (n k) : ℝ) + 5 / (m k : ℝ) + 1 / (s k : ℝ))
      atTop (𝓝 0) := by
    simpa using (h4.add h5).add h1
  refine squeeze_zero' ?_ ?_ hsum
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [hm.eventually_ge_atTop 1, hs.eventually_ge_atTop 1] with k hmk hsk
    have hcw_pos : 0 < chosenWidth (m k) (n k) := by
      unfold chosenWidth; omega
    have hcw_le : chosenWidth (m k) (n k) ≤ m k := min_le_left _ _
    exact (part2 (m k) (chosenWidth (m k) (n k)) (s k) hcw_pos hcw_le hsk).2

private lemma result_congr_of_inspected {s n : ℕ} (T : ProbeTree s n)
    (Q Q' : Fin s → Fin n × Bool) (h : ∀ j ∈ inspected Q T, Q' j = Q j) :
    result Q' T = result Q T := by
  induction T with
  | answer b => rfl
  | read j next ih =>
    have hj : Q' j = Q j := h j (Finset.mem_insert_self j _)
    simp only [result, hj]
    exact ih (Q j) (fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma part4 (n s : ℕ) (c : Fin n) (T : ProbeTree s n)
    (hcorr : ∀ (Q : Fin s → Fin n × Bool) (r : Bool), Function.Injective (fun j => (Q j).1) →
      (∀ j, (Q j).2 = sparseRow c r (Q j).1) →
      (∀ j, (Q j).2 = sparseRow c (result Q T) (Q j).1))
    (Q : Fin s → Fin n × Bool) (hinj : Function.Injective (fun j => (Q j).1))
    (hQ : ∀ j, (Q j).1 ≠ c ∧ (Q j).2 = false) :
    (inspected Q T).card = s := by
  have hall : inspected Q T = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro j₀
    by_contra hnot
    let r' : Bool := !(result Q T)
    let Q' : Fin s → Fin n × Bool := fun j => if j = j₀ then (c, r') else Q j
    have hres : result Q' T = result Q T := by
      apply result_congr_of_inspected T Q Q'
      intro j hj
      have hne : j ≠ j₀ := fun h => hnot (h ▸ hj)
      simp [Q', hne]
    have hinj' : Function.Injective (fun j => (Q' j).1) := by
      intro i j hij
      dsimp only [Q'] at hij
      split_ifs at hij with hi hj
      · rw [hi, hj]
      · exact absurd hij.symm (hQ j).1
      · exact absurd hij (hQ i).1
      · exact hinj hij
    have hsparse : ∀ j, (Q' j).2 = sparseRow c r' (Q' j).1 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [Q', sparseRow]
      · simp [Q', sparseRow, hj, (hQ j).1, (hQ j).2]
    have hbad := hcorr Q' r' hinj' hsparse j₀
    simp only [Q', ↓reduceIte, sparseRow, hres] at hbad
    exact Bool.not_ne_self (result Q T) hbad
  rw [hall, Finset.card_univ, Fintype.card_fin]

private lemma part5 (n s : ℕ) (c : Fin n) (hs : s ≤ n) :
    ((Finset.univ.erase c).powersetCard s).card = (n - 1).choose s ∧
    ((n - 1).choose s : ℝ) / (n.choose s : ℝ) = ((n : ℝ) - s) / n := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin]
  · have hn_pos : 0 < n := Fin.pos c
    have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hnat : (n - 1).choose s * n = n.choose s * (n - s) := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨m, rfl⟩
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      have h1 : (m + 1 - s) * (m + 1).choose s = (m + 1) * m.choose s := by
        by_cases hsm : s ≤ m
        · have hsub : m + 1 - s = (m - s) + 1 := by omega
          rw [hsub]
          have h2 : (m + 1).choose (m - s + 1) = (m + 1).choose s := by
            rw [← Nat.choose_symm (by omega : m - s + 1 ≤ m + 1)]
            congr 1; omega
          have h3 := Nat.add_one_mul_choose_eq m (m - s)
          rw [h2, Nat.choose_symm hsm] at h3
          linarith
        · have h1' : s = m + 1 := by omega
          subst h1'
          rw [Nat.sub_self, zero_mul, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero]
      linarith
    rw [div_eq_div_iff (ne_of_gt hchoose_pos) (ne_of_gt hn_r_pos)]
    have hnat_r : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hs] at hnat_r
    linarith

lemma main_proof : type_of% @OMA.S_mo_294178.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_mo_294178

theorem OMA.solution : type_of% @OMA.S_mo_294178.main :=
  OMA.P_mo_294178.main_proof
