import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1

-- Credit: @Oceanswave
/-!
# Erdős–Hajnal 4-Color 3-Uniform Ramsey Tower Lower Bound (`Erdos564.erdos_564.R1.H1.R1.H1`)

Proves `R_3(k; 4) ≥ 2 ^ (2 ^ (k / 8))` for `k ≥ 16` via:
1. Erdős's 1947 counting argument giving a 2-coloring of `K_N` (`N = 2^t`) with no monochromatic
   `(4 * t)`-clique (`t ≥ 2`);
2. The Erdős–Hajnal 4-color lexicographic stepping-up construction lifting `K_N` to a 4-coloring
   of `K_{2^N}^{(3)}` with no monochromatic `(4 * t + 1)`-clique.
-/

open Filter
open scoped Classical

private lemma exists_good_two_coloring (N s : ℕ) (hs : 2 ≤ s)
    (hbound : 2 * N.choose s < 2 ^ s.choose 2) :
    ∃ χ : Fin N → Fin N → Bool,
      ∀ A : Finset (Fin N), A.card = s →
        ¬ ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x < y → χ x y = b := by
  let E := {p : Fin N × Fin N // p.1 < p.2}
  let EA (A : Finset (Fin N)) : Finset E :=
    Finset.univ.filter (fun p : E => p.1.1 ∈ A ∧ p.1.2 ∈ A)
  have hEA_card : ∀ A : Finset (Fin N), (EA A).card = A.card.choose 2 := by
    intro A
    rw [← Finset.card_powersetCard 2 A]
    refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt p.2)⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro p _ q _ heq
      have hp1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := heq ▸ by simp
      have hp2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := heq ▸ by simp
      have hq1 : q.1.1 ∈ ({p.1.1, p.1.2} : Finset (Fin N)) := heq.symm ▸ by simp
      have hq2 : q.1.2 ∈ ({p.1.1, p.1.2} : Finset (Fin N)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
      have hltp : p.1.1 < p.1.2 := p.2
      have hltq : q.1.1 < q.1.2 := q.2
      apply Subtype.ext
      ext
      · rcases hp1 with h | h <;> rcases hq1 with h' | h' <;> omega
      · rcases hp2 with h | h <;> rcases hq2 with h' | h' <;> omega
    · intro t ht
      obtain ⟨htA, ht2⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ht2
      have hxA : x ∈ A := htA (by simp)
      have hyA : y ∈ A := htA (by simp)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨⟨(x, y), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hyA⟩, rfl⟩
      · exact ⟨⟨(y, x), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, hxA⟩,
          by ext z; simp [or_comm]⟩
  let Bad (A : Finset (Fin N)) (b : Bool) : Finset (E → Bool) :=
    Finset.univ.filter (fun c => ∀ p ∈ EA A, c p = b)
  have hBad_card : ∀ A : Finset (Fin N), A.card = s → ∀ b : Bool,
      2 ^ s.choose 2 * (Bad A b).card = Fintype.card (E → Bool) := by
    intro A hAs b
    let φ : (EA A → Bool) × Bad A b → (E → Bool) := fun ⟨g, ⟨c, _⟩⟩ p =>
      if h : p ∈ EA A then g ⟨p, h⟩ else c p
    have hbij : Function.Bijective φ := by
      constructor
      · rintro ⟨g1, ⟨c1, hc1⟩⟩ ⟨g2, ⟨c2, hc2⟩⟩ heq
        have hg : g1 = g2 := by
          funext ⟨p, hp⟩
          simpa [φ, hp] using congrFun heq p
        have hc : c1 = c2 := by
          funext p
          by_cases hp : p ∈ EA A
          · exact ((Finset.mem_filter.mp hc1).2 p hp).trans ((Finset.mem_filter.mp hc2).2 p hp).symm
          · simpa [φ, hp] using congrFun heq p
        subst hg; subst hc; rfl
      · intro c
        let g : EA A → Bool := fun p => c p.1
        let c0 : E → Bool := fun p => if p ∈ EA A then b else c p
        have hc0 : c0 ∈ Bad A b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => by simp [c0, hp]⟩
        refine ⟨⟨g, ⟨c0, hc0⟩⟩, ?_⟩
        funext p
        by_cases hp : p ∈ EA A <;> simp [φ, g, c0, hp]
    have hcard := Fintype.card_of_bijective hbij
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      hEA_card A, hAs] at hcard
    simpa [Fintype.card_fun, Fintype.card_bool] using hcard
  let AllBad : Finset (E → Bool) :=
    ((Finset.univ : Finset (Fin N)).powersetCard s).biUnion (fun A => Bad A false ∪ Bad A true)
  have hAllBad_lt : AllBad.card < Fintype.card (E → Bool) := by
    have hmul_le : 2 ^ s.choose 2 * AllBad.card ≤ 2 * N.choose s * Fintype.card (E → Bool) := by
      calc 2 ^ s.choose 2 * AllBad.card
          ≤ 2 ^ s.choose 2 * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              (Bad A false ∪ Bad A true).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ ≤ 2 ^ s.choose 2 * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              ((Bad A false).card + (Bad A true).card) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun A _ => Finset.card_union_le _ _)
        _ = ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              (2 ^ s.choose 2 * (Bad A false).card + 2 ^ s.choose 2 * (Bad A true).card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by ring
        _ = ∑ _A ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              (2 * Fintype.card (E → Bool)) := by
            refine Finset.sum_congr rfl fun A hA => ?_
            have hAs := (Finset.mem_powersetCard.mp hA).2
            rw [hBad_card A hAs false, hBad_card A hAs true]
            ring
        _ = N.choose s * (2 * Fintype.card (E → Bool)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ = 2 * N.choose s * Fintype.card (E → Bool) := by ring
    have hEpos : 0 < Fintype.card (E → Bool) := Fintype.card_pos
    have hlt : 2 ^ s.choose 2 * AllBad.card < 2 ^ s.choose 2 * Fintype.card (E → Bool) :=
      lt_of_le_of_lt hmul_le (Nat.mul_lt_mul_of_pos_right hbound hEpos)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hex : ∃ c : E → Bool, c ∉ AllBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (E → Bool)) ⊆ AllBad := fun c _ => hall c
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨fun x y => if h : x < y then c ⟨(x, y), h⟩ else false, fun A hAs ⟨b, hb⟩ => ?_⟩
  apply hc
  refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAs⟩, ?_⟩
  have hcBad : c ∈ Bad A b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    have := hb p.1.1 h1 p.1.2 h2 p.2
    simpa [p.2] using this
  cases b
  · exact Finset.mem_union_left _ hcBad
  · exact Finset.mem_union_right _ hcBad

private def diffIdx {N : ℕ} (x y : Fin N → Bool) (h : x ≠ y) : Fin N :=
  (Finset.univ.filter (fun i : Fin N => x i ≠ y i)).min' (by
    by_contra hemp
    apply h
    funext i
    by_contra hne
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩)

private lemma diffIdx_ne {N : ℕ} {x y : Fin N → Bool} (h : x ≠ y) :
    x (diffIdx x y h) ≠ y (diffIdx x y h) := by
  dsimp only [diffIdx]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i : Fin N => x i ≠ y i)) _)).2

private lemma diffIdx_congr_right {N : ℕ} {x y y' : Fin N → Bool} (hy : y = y')
    (h1 : x ≠ y) (h2 : x ≠ y') : diffIdx x y h1 = diffIdx x y' h2 := by
  subst hy; rfl

private lemma diffIdx_eq_of_lt {N : ℕ} {x y : Fin N → Bool} (h : x ≠ y) {j : Fin N}
    (hj : j < diffIdx x y h) : x j = y j := by
  by_contra hne
  have hmem : j ∈ Finset.univ.filter (fun i : Fin N => x i ≠ y i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
  have hle : diffIdx x y h ≤ j := Finset.min'_le _ j hmem
  exact not_le_of_gt hj hle

private lemma diffIdx_eq_iff {N : ℕ} {x y : Fin N → Bool} (h : x ≠ y) (i : Fin N)
    (hne : x i ≠ y i) (hmin : ∀ j < i, x j = y j) : diffIdx x y h = i := by
  apply le_antisymm
  · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  · by_contra hlt
    exact diffIdx_ne h (hmin _ (lt_of_not_ge hlt))

private def ltV {N : ℕ} (x y : Fin N → Bool) : Prop :=
  ∃ h : x ≠ y, x (diffIdx x y h) = false ∧ y (diffIdx x y h) = true

private lemma ltV_irrefl {N : ℕ} (x : Fin N → Bool) : ¬ ltV x x := fun ⟨h, _⟩ => h rfl

private lemma ltV_asymm {N : ℕ} {x y : Fin N → Bool} (h1 : ltV x y) (h2 : ltV y x) : False := by
  obtain ⟨hne1, hx1, hy1⟩ := h1
  obtain ⟨hne2, hy2, _⟩ := h2
  have hidx : diffIdx y x hne2 = diffIdx x y hne1 := by
    apply diffIdx_eq_iff hne2 (diffIdx x y hne1) (diffIdx_ne hne1).symm
    intro j hj; exact (diffIdx_eq_of_lt hne1 hj).symm
  rw [hidx, hy1] at hy2
  exact absurd hy2 (by decide)

private lemma ltV_trichotomy {N : ℕ} {x y : Fin N → Bool} (h : x ≠ y) : ltV x y ∨ ltV y x := by
  have hne := diffIdx_ne h
  cases hx : x (diffIdx x y h) <;> cases hy : y (diffIdx x y h)
  · exact absurd (hx.trans hy.symm) hne
  · exact Or.inl ⟨h, hx, hy⟩
  · right
    refine ⟨h.symm, ?_, ?_⟩
    · have hidx : diffIdx y x h.symm = diffIdx x y h :=
        diffIdx_eq_iff h.symm _ hne.symm fun j hj => (diffIdx_eq_of_lt h hj).symm
      rw [hidx]; exact hy
    · have hidx : diffIdx y x h.symm = diffIdx x y h :=
        diffIdx_eq_iff h.symm _ hne.symm fun j hj => (diffIdx_eq_of_lt h hj).symm
      rw [hidx]; exact hx
  · exact absurd (hx.trans hy.symm) hne

private lemma ltV_triple {N : ℕ} {x y z : Fin N → Bool}
    (hxy : ltV x y) (hyz : ltV y z) :
    ∃ hxz : x ≠ z, ltV x z ∧
      diffIdx x y hxy.1 ≠ diffIdx y z hyz.1 ∧
      diffIdx x z hxz = min (diffIdx x y hxy.1) (diffIdx y z hyz.1) := by
  obtain ⟨hne1, hx1, hy1⟩ := hxy
  obtain ⟨hne2, hy2, hz2⟩ := hyz
  set i := diffIdx x y hne1
  set j := diffIdx y z hne2
  have hij : i ≠ j := by
    intro heq
    rw [heq, hy2] at hy1
    exact absurd hy1 (by decide)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hyzi : y i = z i := diffIdx_eq_of_lt hne2 hlt
    have hxz : x ≠ z := fun heq => by
      rw [heq, ← hyzi, hy1] at hx1; exact absurd hx1 (by decide)
    have hidx : diffIdx x z hxz = i := by
      apply diffIdx_eq_iff hxz i (by rw [hx1, ← hyzi, hy1]; decide)
      intro r hr
      exact (diffIdx_eq_of_lt hne1 hr).trans (diffIdx_eq_of_lt hne2 (hr.trans hlt))
    refine ⟨hxz, ⟨hxz, by rw [hidx]; exact hx1, by rw [hidx, ← hyzi]; exact hy1⟩, hij, ?_⟩
    rw [hidx, min_eq_left hlt.le]
  · have hxyj : x j = y j := diffIdx_eq_of_lt hne1 hgt
    have hxz : x ≠ z := fun heq => by
      rw [heq, hz2] at hxyj; rw [hy2] at hxyj; exact absurd hxyj (by decide)
    have hidx : diffIdx x z hxz = j := by
      apply diffIdx_eq_iff hxz j (by rw [hxyj, hy2, hz2]; decide)
      intro r hr
      exact (diffIdx_eq_of_lt hne1 (hr.trans hgt)).trans (diffIdx_eq_of_lt hne2 hr)
    refine ⟨hxz, ⟨hxz, by rw [hidx, hxyj]; exact hy2, by rw [hidx]; exact hz2⟩, hij, ?_⟩
    rw [hidx, min_eq_right hgt.le]

private lemma sort_finset_ltV {N : ℕ} : ∀ (n : ℕ) (S : Finset (Fin N → Bool)), S.card = n →
    ∃ v : Fin n → (Fin N → Bool), (∀ i, v i ∈ S) ∧ (∀ i j : Fin n, i < j → ltV (v i) (v j)) := by
  intro n
  induction n with
  | zero => intro S _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hex_min : ∃ m ∈ S, ∀ x ∈ S, x ≠ m → ltV m x := by
      clear hS
      induction S using Finset.induction_on with
      | empty => cases hSne with | intro x hx => exact absurd hx (Finset.notMem_empty x)
      | insert a s ha ihs =>
        by_cases hs : s.Nonempty
        · obtain ⟨m, hm, hmin⟩ := ihs hs
          have ham : a ≠ m := fun h => ha (h ▸ hm)
          rcases ltV_trichotomy ham with halt | hmlt
          · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact absurd rfl hxa
            · by_cases hxm : x = m
              · subst hxm; exact halt
              · exact (ltV_triple halt (hmin x hxs hxm)).2.1
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact hmlt
            · exact hmin x hxs hxm
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa =>
            absurd (Finset.mem_singleton.mp hx) hxa⟩
    obtain ⟨m, hmS, hmmin⟩ := hex_min
    have her : (S.erase m).card = n := by rw [Finset.card_erase_of_mem hmS, hS]; omega
    obtain ⟨w, hwS, hwlt⟩ := ih (S.erase m) her
    refine ⟨Fin.cases m w, ?_, ?_⟩
    · intro i
      refine Fin.cases hmS (fun j => Finset.mem_of_mem_erase (hwS j)) i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
        exact hmmin (w j') (Finset.mem_of_mem_erase (hwS j')) (Finset.ne_of_mem_erase (hwS j'))
      · refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun j' h => ?_) j
        exact hwlt i' j' (Fin.succ_lt_succ_iff.mp h)

private lemma triple_eq_of_ltV {N : ℕ} {x y z a b c : Fin N → Bool}
    (heq : ({x, y, z} : Finset (Fin N → Bool)) = {a, b, c})
    (hxy : ltV x y) (hyz : ltV y z) (hab : ltV a b) (hbc : ltV b c) :
    x = a ∧ y = b ∧ z = c := by
  have hxz : ltV x z := (ltV_triple hxy hyz).2.1
  have hac : ltV a c := (ltV_triple hab hbc).2.1
  have hxa : x = a := by
    have ha_mem : a ∈ ({x, y, z} : Finset (Fin N → Bool)) := heq ▸ by simp
    have hx_mem : x ∈ ({a, b, c} : Finset (Fin N → Bool)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hx_mem
    rcases ha_mem with rfl | rfl | rfl
    · rfl
    · exfalso
      rcases hx_mem with rfl | rfl | rfl
      · exact ltV_irrefl _ hxy
      · exact ltV_asymm hxy hab
      · exact ltV_asymm hxy hac
    · exfalso
      rcases hx_mem with rfl | rfl | rfl
      · exact ltV_irrefl _ hxz
      · exact ltV_asymm hxz hab
      · exact ltV_asymm hxz hac
  have hzc : z = c := by
    have hc_mem : c ∈ ({x, y, z} : Finset (Fin N → Bool)) := heq ▸ by simp
    have hz_mem : z ∈ ({a, b, c} : Finset (Fin N → Bool)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hz_mem
    rcases hc_mem with rfl | rfl | rfl
    · exfalso
      rcases hz_mem with rfl | rfl | rfl
      · exact ltV_asymm hxz hac
      · exact ltV_asymm hxz hbc
      · exact ltV_irrefl _ hxz
    · exfalso
      rcases hz_mem with rfl | rfl | rfl
      · exact ltV_asymm hyz hac
      · exact ltV_asymm hyz hbc
      · exact ltV_irrefl _ hyz
    · rfl
  have hyb : y = b := by
    have hy_mem : y ∈ ({a, b, c} : Finset (Fin N → Bool)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with h | h | h
    · exact absurd (h.trans hxa.symm) hxy.1.symm
    · exact h
    · exact absurd (h.trans hzc.symm) hyz.1
  exact ⟨hxa, hyb, hzc⟩

private lemma stepping_up_four (N s : ℕ) (hs : 2 ≤ s) (χ : Fin N → Fin N → Bool)
    (hχ : ∀ A : Finset (Fin N), A.card = s → ¬ ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x < y → χ x y = b) :
    ∃ F : Finset (Fin N → Bool) → Fin 4,
      ∀ S : Finset (Fin N → Bool), S.card = s + 1 →
        ¬ ∃ b : Fin 4, ∀ e : Finset (Fin N → Bool), e ⊆ S → e.card = 3 → F e = b := by
  let colTriple (x y z : Fin N → Bool) (hxy : ltV x y) (hyz : ltV y z) : Fin 4 :=
    let i1 := diffIdx x y hxy.1
    let i2 := diffIdx y z hyz.1
    if i1 < i2 then (if χ i1 i2 then 0 else 1) else (if χ i2 i1 then 2 else 3)
  let F : Finset (Fin N → Bool) → Fin 4 := fun e =>
    if h : ∃ x y z, e = {x, y, z} ∧ ltV x y ∧ ltV y z then
      let x := h.choose
      let y := h.choose_spec.choose
      let z := h.choose_spec.choose_spec.choose
      let hp := h.choose_spec.choose_spec.choose_spec
      colTriple x y z hp.2.1 hp.2.2
    else 0
  have hF_eval : ∀ {x y z : Fin N → Bool} (hxy : ltV x y) (hyz : ltV y z),
      F {x, y, z} = colTriple x y z hxy hyz := by
    intro x y z hxy hyz
    have hex : ∃ a b c, ({x, y, z} : Finset (Fin N → Bool)) = {a, b, c} ∧ ltV a b ∧ ltV b c :=
      ⟨x, y, z, rfl, hxy, hyz⟩
    dsimp only [F]
    rw [dif_pos hex]
    have hp := hex.choose_spec.choose_spec.choose_spec
    obtain ⟨hxa, hyb, hzc⟩ := triple_eq_of_ltV hp.1 hxy hyz hp.2.1 hp.2.2
    have hcongr : ∀ {a b c x y z : Fin N → Bool} (ha : x = a) (hb : y = b) (hc : z = c)
        (h1 : ltV a b) (h2 : ltV b c) (h3 : ltV x y) (h4 : ltV y z),
        colTriple a b c h1 h2 = colTriple x y z h3 h4 := by
      rintro a b c _ _ _ rfl rfl rfl _ _ _ _; rfl
    exact hcongr hxa hyb hzc hp.2.1 hp.2.2 hxy hyz
  refine ⟨F, fun S hScard ⟨b, hb⟩ => ?_⟩
  obtain ⟨v, hvS, hvlt⟩ := sort_finset_ltV (s + 1) S hScard
  let d : Fin s → Fin N := fun r => diffIdx (v r.castSucc) (v r.succ) (hvlt r.castSucc r.succ (by simp)).1
  have htriple_col : ∀ {p q r : Fin (s + 1)} (hpq : p < q) (hqr : q < r),
      colTriple (v p) (v q) (v r) (hvlt p q hpq) (hvlt q r hqr) = b := by
    intro p q r hpq hqr
    rw [← hF_eval (hvlt p q hpq) (hvlt q r hqr)]
    apply hb
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact hvS _
    · have h1 : v p ≠ v q := (hvlt p q hpq).1
      have h2 : v p ≠ v r := (hvlt p r (hpq.trans hqr)).1
      have h3 : v q ≠ v r := (hvlt q r hqr).1
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h3]
      · simp [h1, h2]
  have hmono_of_inc : (∀ r : Fin (s - 1), d ⟨r.1, by omega⟩ < d ⟨r.1 + 1, by omega⟩) → StrictMono d := by
    intro hinc a b hab
    have hab' : a.1 < b.1 := hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab'
    have hgo : ∀ m : ℕ, ∀ (ha : a.1 + m < s), m > 0 → d a < d ⟨a.1 + m, ha⟩ := by
      intro m
      induction m with
      | zero => intro _ h0; omega
      | succ m ih =>
        intro ha _
        by_cases hm0 : m = 0
        · subst hm0; exact hinc ⟨a.1, by omega⟩
        · exact (ih (by omega) (by omega)).trans (hinc ⟨a.1 + m, by omega⟩)
    have h' := hgo (k + 1) (by omega) (by omega)
    have heq : (⟨a.1 + (k + 1), by omega⟩ : Fin s) = b := Fin.ext (by dsimp only; omega)
    rwa [heq] at h'
  have hanti_of_dec : (∀ r : Fin (s - 1), d ⟨r.1 + 1, by omega⟩ < d ⟨r.1, by omega⟩) → StrictAnti d := by
    intro hdec a b hab
    have hab' : a.1 < b.1 := hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab'
    have hgo : ∀ m : ℕ, ∀ (ha : a.1 + m < s), m > 0 → d ⟨a.1 + m, ha⟩ < d a := by
      intro m
      induction m with
      | zero => intro _ h0; omega
      | succ m ih =>
        intro ha _
        by_cases hm0 : m = 0
        · subst hm0; exact hdec ⟨a.1, by omega⟩
        · exact (hdec ⟨a.1 + m, by omega⟩).trans (ih (by omega) (by omega))
    have h' := hgo (k + 1) (by omega) (by omega)
    have heq : (⟨a.1 + (k + 1), by omega⟩ : Fin s) = b := Fin.ext (by dsimp only; omega)
    rwa [heq] at h'
  have hmin_inc : (∀ r : Fin (s - 1), d ⟨r.1, by omega⟩ < d ⟨r.1 + 1, by omega⟩) →
      ∀ (p q : Fin (s + 1)) (hpq : p < q), diffIdx (v p) (v q) (hvlt p q hpq).1 = d ⟨p.1, by omega⟩ := by
    intro hinc p q hpq
    have hmono := hmono_of_inc hinc
    have hpq' : p.1 < q.1 := hpq
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpq'
    have hgo : ∀ m : ℕ, ∀ (hq : p.1 + m + 1 < s + 1),
        diffIdx (v p) (v ⟨p.1 + m + 1, hq⟩) (hvlt p ⟨p.1 + m + 1, hq⟩ (by simp [Fin.lt_def])).1 =
          d ⟨p.1, by omega⟩ := by
      intro m
      induction m with
      | zero => intro hq; rfl
      | succ m ih =>
        intro hq
        let q1 : Fin (s + 1) := ⟨p.1 + m + 1, by omega⟩
        let q2 : Fin (s + 1) := ⟨p.1 + m + 2, hq⟩
        have hlt1 : p < q1 := by simp [q1, Fin.lt_def]
        have hlt2 : q1 < q2 := by simp [q1, q2, Fin.lt_def]
        have htr := ltV_triple (hvlt p q1 hlt1) (hvlt q1 q2 hlt2)
        have h1 := ih (by omega)
        have h2 : diffIdx (v q1) (v q2) (hvlt q1 q2 hlt2).1 = d ⟨p.1 + m + 1, by omega⟩ := rfl
        have hlt_d : d ⟨p.1, by omega⟩ < d ⟨p.1 + m + 1, by omega⟩ :=
          hmono (by simp [Fin.lt_def])
        have hmin := htr.2.2.2
        rw [h1, h2, min_eq_left hlt_d.le] at hmin
        exact (diffIdx_congr_right rfl _ _).trans hmin
    have hres := hgo m (by omega)
    have hqeq : (⟨p.1 + m + 1, by omega⟩ : Fin (s + 1)) = q := Fin.ext (by dsimp only; omega)
    exact (diffIdx_congr_right (congrArg v hqeq.symm) _ _).trans hres
  have hmin_dec : (∀ r : Fin (s - 1), d ⟨r.1 + 1, by omega⟩ < d ⟨r.1, by omega⟩) →
      ∀ (p q : Fin (s + 1)) (hpq : p < q), diffIdx (v p) (v q) (hvlt p q hpq).1 = d ⟨q.1 - 1, by omega⟩ := by
    intro hdec p q hpq
    have hanti := hanti_of_dec hdec
    have hpq' : p.1 < q.1 := hpq
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpq'
    have hgo : ∀ m : ℕ, ∀ (hq : p.1 + m + 1 < s + 1),
        diffIdx (v p) (v ⟨p.1 + m + 1, hq⟩) (hvlt p ⟨p.1 + m + 1, hq⟩ (by simp [Fin.lt_def])).1 =
          d ⟨p.1 + m, by omega⟩ := by
      intro m
      induction m with
      | zero => intro hq; rfl
      | succ m ih =>
        intro hq
        let q1 : Fin (s + 1) := ⟨p.1 + m + 1, by omega⟩
        let q2 : Fin (s + 1) := ⟨p.1 + m + 2, hq⟩
        have hlt1 : p < q1 := by simp [q1, Fin.lt_def]
        have hlt2 : q1 < q2 := by simp [q1, q2, Fin.lt_def]
        have htr := ltV_triple (hvlt p q1 hlt1) (hvlt q1 q2 hlt2)
        have h1 := ih (by omega)
        have h2 : diffIdx (v q1) (v q2) (hvlt q1 q2 hlt2).1 = d ⟨p.1 + m + 1, by omega⟩ := rfl
        have hlt_d : d ⟨p.1 + m + 1, by omega⟩ < d ⟨p.1 + m, by omega⟩ :=
          hanti (by simp [Fin.lt_def])
        have hmin := htr.2.2.2
        rw [h1, h2, min_eq_right hlt_d.le] at hmin
        exact (diffIdx_congr_right rfl _ _).trans hmin
    have hres := hgo m (by omega)
    have hqeq : (⟨p.1 + m + 1, by omega⟩ : Fin (s + 1)) = q := Fin.ext (by dsimp only; omega)
    have hqsub : (⟨p.1 + m, by omega⟩ : Fin s) = ⟨q.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hqsub] at hres
    exact (diffIdx_congr_right (congrArg v hqeq.symm) _ _).trans hres
  fin_cases b
  · -- Color 0: i1 < i2 ∧ χ i1 i2 = true
    have hinc : ∀ r : Fin (s - 1), d ⟨r.1, by omega⟩ < d ⟨r.1 + 1, by omega⟩ := by
      intro r
      have hc := htriple_col (p := ⟨r.1, by omega⟩) (q := ⟨r.1 + 1, by omega⟩)
        (r := ⟨r.1 + 2, by omega⟩) (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt <;> first | exact hlt | exact absurd hc (by decide)
    have hd_strict : StrictMono d := hmono_of_inc hinc
    let A := Finset.univ.image d
    have hAs : A.card = s := by
      rw [Finset.card_image_of_injective _ hd_strict.injective, Finset.card_univ, Fintype.card_fin]
    refine hχ A hAs ⟨true, fun x hx y hy hxy => ?_⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p < q := hd_strict.lt_iff_lt.mp hxy
    have hpqC : p.castSucc < q.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hpq
    have hc := htriple_col (p := p.castSucc) (q := q.castSucc) (r := q.succ) hpqC (by simp [Fin.lt_def])
    dsimp only [colTriple] at hc
    have h1 := hmin_inc hinc p.castSucc q.castSucc hpqC
    have hpeq : (⟨p.castSucc.1, by omega⟩ : Fin s) = p := Fin.ext rfl
    rw [hpeq] at h1
    have h2 : diffIdx (v q.castSucc) (v q.succ) (hvlt q.castSucc q.succ (by simp [Fin.lt_def])).1 = d q := rfl
    rw [h1, h2, if_pos hxy] at hc
    cases hχv : χ (d p) (d q)
    · rw [hχv] at hc; exact absurd hc (by decide)
    · rfl
  · -- Color 1: i1 < i2 ∧ χ i1 i2 = false
    have hinc : ∀ r : Fin (s - 1), d ⟨r.1, by omega⟩ < d ⟨r.1 + 1, by omega⟩ := by
      intro r
      have hc := htriple_col (p := ⟨r.1, by omega⟩) (q := ⟨r.1 + 1, by omega⟩)
        (r := ⟨r.1 + 2, by omega⟩) (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt <;> first | exact hlt | exact absurd hc (by decide)
    have hd_strict : StrictMono d := hmono_of_inc hinc
    let A := Finset.univ.image d
    have hAs : A.card = s := by
      rw [Finset.card_image_of_injective _ hd_strict.injective, Finset.card_univ, Fintype.card_fin]
    refine hχ A hAs ⟨false, fun x hx y hy hxy => ?_⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p < q := hd_strict.lt_iff_lt.mp hxy
    have hpqC : p.castSucc < q.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hpq
    have hc := htriple_col (p := p.castSucc) (q := q.castSucc) (r := q.succ) hpqC (by simp [Fin.lt_def])
    dsimp only [colTriple] at hc
    have h1 := hmin_inc hinc p.castSucc q.castSucc hpqC
    have hpeq : (⟨p.castSucc.1, by omega⟩ : Fin s) = p := Fin.ext rfl
    rw [hpeq] at h1
    have h2 : diffIdx (v q.castSucc) (v q.succ) (hvlt q.castSucc q.succ (by simp [Fin.lt_def])).1 = d q := rfl
    rw [h1, h2, if_pos hxy] at hc
    cases hχv : χ (d p) (d q)
    · rfl
    · rw [hχv] at hc; exact absurd hc (by decide)
  · -- Color 2: i2 < i1 ∧ χ i2 i1 = true
    have hdec : ∀ r : Fin (s - 1), d ⟨r.1 + 1, by omega⟩ < d ⟨r.1, by omega⟩ := by
      intro r
      have hc := htriple_col (p := ⟨r.1, by omega⟩) (q := ⟨r.1 + 1, by omega⟩)
        (r := ⟨r.1 + 2, by omega⟩) (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      have hne := (ltV_triple (hvlt ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (by simp [Fin.lt_def]))
        (hvlt ⟨r.1 + 1, by omega⟩ ⟨r.1 + 2, by omega⟩ (by simp [Fin.lt_def]))).2.2.1
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      · exact absurd hc (by decide)
    have hd_anti : StrictAnti d := hanti_of_dec hdec
    let A := Finset.univ.image d
    have hAs : A.card = s := by
      rw [Finset.card_image_of_injective _ hd_anti.injective, Finset.card_univ, Fintype.card_fin]
    refine hχ A hAs ⟨true, fun x hx y hy hxy => ?_⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p < q := hd_anti.lt_iff_gt.mp hxy
    have hpqS : p.succ < q.succ := Fin.succ_lt_succ_iff.mpr hpq
    have hc := htriple_col (p := p.castSucc) (q := p.succ) (r := q.succ) (by simp [Fin.lt_def]) hpqS
    dsimp only [colTriple] at hc
    have h1 : diffIdx (v p.castSucc) (v p.succ) (hvlt p.castSucc p.succ (by simp [Fin.lt_def])).1 = d p := rfl
    have h2 := hmin_dec hdec p.succ q.succ hpqS
    have hqeq : (⟨q.succ.1 - 1, by omega⟩ : Fin s) = q := Fin.ext (by simp)
    rw [hqeq] at h2
    rw [h1, h2, if_neg (not_lt_of_gt hxy)] at hc
    cases hχv : χ (d q) (d p)
    · rw [hχv] at hc; exact absurd hc (by decide)
    · rfl
  · -- Color 3: i2 < i1 ∧ χ i2 i1 = false
    have hdec : ∀ r : Fin (s - 1), d ⟨r.1 + 1, by omega⟩ < d ⟨r.1, by omega⟩ := by
      intro r
      have hc := htriple_col (p := ⟨r.1, by omega⟩) (q := ⟨r.1 + 1, by omega⟩)
        (r := ⟨r.1 + 2, by omega⟩) (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      have hne := (ltV_triple (hvlt ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (by simp [Fin.lt_def]))
        (hvlt ⟨r.1 + 1, by omega⟩ ⟨r.1 + 2, by omega⟩ (by simp [Fin.lt_def]))).2.2.1
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hd_anti : StrictAnti d := hanti_of_dec hdec
    let A := Finset.univ.image d
    have hAs : A.card = s := by
      rw [Finset.card_image_of_injective _ hd_anti.injective, Finset.card_univ, Fintype.card_fin]
    refine hχ A hAs ⟨false, fun x hx y hy hxy => ?_⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p < q := hd_anti.lt_iff_gt.mp hxy
    have hpqS : p.succ < q.succ := Fin.succ_lt_succ_iff.mpr hpq
    have hc := htriple_col (p := p.castSucc) (q := p.succ) (r := q.succ) (by simp [Fin.lt_def]) hpqS
    dsimp only [colTriple] at hc
    have h1 : diffIdx (v p.castSucc) (v p.succ) (hvlt p.castSucc p.succ (by simp [Fin.lt_def])).1 = d p := rfl
    have h2 := hmin_dec hdec p.succ q.succ hpqS
    have hqeq : (⟨q.succ.1 - 1, by omega⟩ : Fin s) = q := Fin.ext (by simp)
    rw [hqeq] at h2
    rw [h1, h2, if_neg (not_lt_of_gt hxy)] at hc
    cases hχv : χ (d q) (d p)
    · rfl
    · rw [hχv] at hc; exact absurd hc (by decide)

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R1.H1 := by
  refine ⟨1 / 8, by norm_num, eventually_atTop.mpr ⟨16, fun k hk m hforce => ?_⟩⟩
  let t : ℕ := (k - 1) / 4
  have ht2 : 2 ≤ t := by omega
  let s : ℕ := 4 * t
  have hs_le : s + 1 ≤ k := by omega
  let N : ℕ := 2 ^ t
  let M : ℕ := 2 ^ N
  have hbound : 2 * N.choose s < 2 ^ s.choose 2 := by
    have hch : N.choose s ≤ N ^ s := by
      have hQ : (N.choose s : ℚ) ≤ (N : ℚ) ^ s :=
        (Nat.choose_le_pow_div s N).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos s))
      exact_mod_cast hQ
    have hpow : N ^ s = 2 ^ (4 * t ^ 2) := by
      dsimp only [N, s]
      rw [← pow_mul]
      congr 1; ring
    have hexp : 4 * t ^ 2 + 1 < s.choose 2 := by
      have hs2 : s.choose 2 = s * (s - 1) / 2 := Nat.choose_two_right s
      rw [hs2]
      have heven : s * (s - 1) = 2 * (2 * t * (4 * t - 1)) := by
        dsimp only [s]; ring
      rw [heven, Nat.mul_div_cancel_left _ (by decide)]
      have : 4 * t - 1 + 1 = 4 * t := by omega
      nlinarith
    calc 2 * N.choose s ≤ 2 * 2 ^ (4 * t ^ 2) := Nat.mul_le_mul_left 2 (hpow ▸ hch)
      _ = 2 ^ (4 * t ^ 2 + 1) := by rw [pow_succ 2 (4 * t ^ 2), mul_comm]
      _ < 2 ^ s.choose 2 := Nat.pow_lt_pow_right (by decide) hexp
  obtain ⟨χ, hχ⟩ := exists_good_two_coloring N s (by omega) hbound
  obtain ⟨F, hF⟩ := stepping_up_four N s (by omega) χ hχ
  have hMle : M ≤ m := by
    by_contra hlt
    have hmM : m ≤ M := by omega
    have hcardV : Fintype.card (Fin N → Bool) = M := by
      simp [M, N, Fintype.card_fun]
    let eV : Fin M ≃ (Fin N → Bool) := (Fintype.equivFinOfCardEq hcardV).symm
    let emb : Fin m ↪ (Fin N → Bool) := (Fin.castLEEmb hmM).trans eV.toEmbedding
    let f : Finset (Fin m) → Fin 4 := fun e => F (e.map emb)
    obtain ⟨S, hSk, b, hb⟩ := hforce f
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ S.card by omega)
    refine hF (S'.map emb) (by rw [Finset.card_map, hS'card]) ⟨b, fun e he he3 => ?_⟩
    let e0 : Finset (Fin m) := S'.filter (fun x => emb x ∈ e)
    have he0_map : e0.map emb = e := by
      ext y
      simp only [e0, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
      · intro hy
        obtain ⟨x, hxS', rfl⟩ := Finset.mem_map.mp (he hy)
        exact ⟨x, ⟨hxS', hy⟩, rfl⟩
    have he0_card : e0.card = 3 := by
      have := Finset.card_map emb (s := e0); rw [he0_map, he3] at this; exact this.symm
    rw [← he0_map]
    exact hb e0 ((Finset.filter_subset _ S').trans hS'sub) he0_card
  have h1 : (1 / 8 : ℝ) * (k : ℝ) ≤ (t : ℝ) := by
    have : k ≤ 8 * t := by omega
    have hR : (k : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (2 : ℝ) ^ ((1 / 8 : ℝ) * (k : ℝ)) ≤ (N : ℝ) := by
    calc (2 : ℝ) ^ ((1 / 8 : ℝ) * (k : ℝ))
        ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((2 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ = (N : ℝ) := rfl
  calc (2 : ℝ) ^ (2 : ℝ) ^ ((1 / 8 : ℝ) * (k : ℝ))
      ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    _ = (M : ℝ) := by rw [Real.rpow_natCast]; dsimp only [M]; norm_cast
    _ ≤ (m : ℝ) := by exact_mod_cast hMle
