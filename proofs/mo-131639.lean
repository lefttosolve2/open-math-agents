import OMAStatements.S_mo_131639

open OMA.S_mo_131639

namespace OMA.P_mo_131639

private theorem eq_of_eq_punit {A : Type} (h : A = PUnit) (x y : A) : x = y := by
  cases h; cases x; cases y; rfl

-- ============================================================================
-- Section 1: Part 1 — General Bigraded Slope-Attainment Obstruction
-- ============================================================================

private theorem inHomogIdeal_zero {R : Type} [CommRing R] (G : BigradedAlg R)
    (gens : List (Σ p : Nat × Nat, G.Piece p.1 p.2)) (n m : Nat) :
    InHomogIdeal G gens n m (G.zero n m) := by
  induction gens with
  | nil => rfl
  | cons hd tl ih => exact Or.inl ih

private theorem inHomogIdeal_mem_mul {R : Type} [CommRing R] (G : BigradedAlg R)
    (hG : IsValidBigradedAlg G)
    (gens : List (Σ p : Nat × Nat, G.Piece p.1 p.2))
    (entry : Σ p : Nat × Nat, G.Piece p.1 p.2) (hmem : entry ∈ gens)
    (n' m' n m : Nat) (hn : n' + entry.1.1 = n) (hm : m' + entry.1.2 = m)
    (c : G.Piece n' m') :
    InHomogIdeal G gens n m (hn ▸ hm ▸ G.mul c entry.2) := by
  induction gens with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · right
        refine ⟨n', m', hn, hm, c, G.zero n m, inHomogIdeal_zero G tl n m, ?_⟩
        exact (hG.1 _).symm
      · exact Or.inl (ih htl)

private theorem list_max_slope (l : List (Nat × Nat))
    (hne : l ≠ []) (hpos : ∀ p ∈ l, 1 ≤ p.1) :
    ∃ p0 ∈ l, ∀ p ∈ l, p.2 * p0.1 ≤ p0.2 * p.1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
      cases tl with
      | nil =>
          refine ⟨a, List.mem_cons_self, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hnil
          · exact Nat.le_refl _
          · cases hnil
      | cons b rest =>
          have hpos_tl : ∀ p ∈ b :: rest, 1 ≤ p.1 :=
            fun p hp => hpos p (List.mem_cons_of_mem a hp)
          rcases ih (List.cons_ne_nil b rest) hpos_tl with ⟨p0, hp0_mem, hp0_max⟩
          have ha1 : 1 ≤ a.1 := hpos a List.mem_cons_self
          have hp01 : 1 ≤ p0.1 := hpos_tl p0 hp0_mem
          by_cases hcmp : a.2 * p0.1 ≤ p0.2 * a.1
          · refine ⟨p0, List.mem_cons_of_mem a hp0_mem, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hptl
            · exact hcmp
            · exact hp0_max p hptl
          · refine ⟨a, List.mem_cons_self, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hptl
            · exact Nat.le_refl _
            · have hq : p.2 * p0.1 ≤ p0.2 * p.1 := hp0_max p hptl
              have hlt : p0.2 * a.1 ≤ a.2 * p0.1 := by omega
              have h1 : p.2 * a.1 * p0.1 ≤ a.2 * p.1 * p0.1 := by
                calc p.2 * a.1 * p0.1
                    = (p.2 * p0.1) * a.1 := by
                        rw [Nat.mul_assoc, Nat.mul_comm a.1 p0.1, ← Nat.mul_assoc]
                  _ ≤ (p0.2 * p.1) * a.1 := Nat.mul_le_mul_right a.1 hq
                  _ = (p0.2 * a.1) * p.1 := by
                        rw [Nat.mul_assoc, Nat.mul_comm p.1 a.1, ← Nat.mul_assoc]
                  _ ≤ (a.2 * p0.1) * p.1 := Nat.mul_le_mul_right p.1 hlt
                  _ = a.2 * p.1 * p0.1 := by
                        rw [Nat.mul_assoc, Nat.mul_comm p0.1 p.1, ← Nat.mul_assoc]
              exact Nat.le_of_mul_le_mul_right h1 (by omega)

private theorem inHomogIdeal_slope_step {R : Type} [CommRing R] (G : BigradedAlg R)
    (hG : IsValidBigradedAlg G)
    (n0 m0 : Nat)
    (n : Nat)
    (hih : ∀ k < n, ∀ m' (c : G.Piece k m'), c ≠ G.zero k m' → m' * n0 ≤ m0 * k) :
    ∀ (sub : List (Σ p : Nat × Nat, G.Piece p.1 p.2)),
      (∀ entry ∈ sub, 1 ≤ entry.1.1 ∧ entry.1.2 * n0 ≤ m0 * entry.1.1) →
      ∀ m (x : G.Piece n m), x ≠ G.zero n m → InHomogIdeal G sub n m x → m * n0 ≤ m0 * n := by
  intro sub
  induction sub with
  | nil =>
      intro _ m x hx hmem
      exact absurd hmem hx
  | cons entry rest ih_sub =>
      intro hsub m x hx hmem
      have hrest : ∀ e ∈ rest, 1 ≤ e.1.1 ∧ e.1.2 * n0 ≤ m0 * e.1.1 :=
        fun e he => hsub e (List.mem_cons_of_mem entry he)
      rcases hmem with h_in_rest | h_decomp
      · exact ih_sub hrest m x hx h_in_rest
      · rcases entry with ⟨⟨ng, mg⟩, g⟩
        rcases h_decomp with ⟨n', m', hn, hm, c, r, hr_mem, hx_eq⟩
        subst hn
        subst hm
        have hentry : 1 ≤ ng ∧ mg * n0 ≤ m0 * ng := hsub ⟨⟨ng, mg⟩, g⟩ List.mem_cons_self
        by_cases hc : c = G.zero n' m'
        · subst hc
          rw [hG.2.2.2.1 g, hG.2.1 r] at hx_eq
          rw [hx_eq] at hx
          exact ih_sub hrest (m' + mg) r hx hr_mem
        · have hc_bound : m' * n0 ≤ m0 * n' := by
            cases n' with
            | zero =>
                cases m' with
                | zero => simp only [Nat.zero_mul, Nat.mul_zero, Nat.le_refl]
                | succ m'' => exact absurd (hG.2.2.2.2 m'' c) hc
            | succ k =>
                have hlt : k + 1 < k + 1 + ng := by omega
                exact hih (k + 1) hlt m' c hc
          calc (m' + mg) * n0
              = m' * n0 + mg * n0 := Nat.add_mul m' mg n0
            _ ≤ m0 * n' + m0 * ng := Nat.add_le_add hc_bound hentry.2
            _ = m0 * (n' + ng) := (Nat.mul_add m0 n' ng).symm

private theorem part1_slope_attainment {R : Type} [CommRing R] (G : BigradedAlg R)
    (hG : IsValidBigradedAlg G)
    (hfg : HasFinGenIrrelIdeal G)
    (hne : ∃ n m, 1 ≤ n ∧ HasNonzeroPiece G n m) :
    ∃ n0 m0, 1 ≤ n0 ∧ HasNonzeroPiece G n0 m0 ∧
      ∀ n m, 1 ≤ n → HasNonzeroPiece G n m → m * n0 ≤ m0 * n := by
  rcases hfg with ⟨gens, hgens_ok, hgens_span⟩
  have hgens_ne : gens ≠ [] := by
    intro hnil
    rcases hne with ⟨n, m, hn, x, hx⟩
    have hmem := hgens_span n m hn x
    rw [hnil] at hmem
    exact hx hmem
  let pairs := gens.map (fun e => e.1)
  have hpairs_ne : pairs ≠ [] := by
    intro h
    exact hgens_ne (List.map_eq_nil_iff.mp h)
  have hpairs_pos : ∀ p ∈ pairs, 1 ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    exact (hgens_ok e he).1
  rcases list_max_slope pairs hpairs_ne hpairs_pos with ⟨⟨n0, m0⟩, hp0_mem, hp0_max⟩
  rcases List.mem_map.mp hp0_mem with ⟨e0, he0_mem, he0_eq⟩
  have hn0 : 1 ≤ n0 := by
    have h := (hgens_ok e0 he0_mem).1
    rw [he0_eq] at h
    exact h
  have hnz0 : HasNonzeroPiece G n0 m0 := by
    rcases e0 with ⟨⟨ne0, me0⟩, ge0⟩
    have hok := (hgens_ok ⟨⟨ne0, me0⟩, ge0⟩ he0_mem).2
    cases he0_eq
    exact ⟨ge0, hok⟩
  have hgens_slope : ∀ e ∈ gens, 1 ≤ e.1.1 ∧ e.1.2 * n0 ≤ m0 * e.1.1 := by
    intro e he
    refine ⟨(hgens_ok e he).1, ?_⟩
    exact hp0_max e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hstrong : ∀ N, ∀ n < N, ∀ m (x : G.Piece n m), x ≠ G.zero n m → m * n0 ≤ m0 * n := by
    intro N
    induction N with
    | zero => intro n hn; omega
    | succ K ih =>
        intro n hn m x hx
        cases n with
        | zero =>
            cases m with
            | zero => simp only [Nat.zero_mul, Nat.mul_zero, Nat.le_refl]
            | succ m' => exact absurd (hG.2.2.2.2 m' x) hx
        | succ n' =>
            have hih_lt : ∀ k < n' + 1, ∀ m' (c : G.Piece k m'), c ≠ G.zero k m' → m' * n0 ≤ m0 * k := by
              intro k hk
              exact ih k (by omega)
            exact inHomogIdeal_slope_step G hG n0 m0 (n' + 1) hih_lt gens hgens_slope m x hx
              (hgens_span (n' + 1) m (by omega) x)
  refine ⟨n0, m0, hn0, hnz0, fun n m _ hnz => ?_⟩
  rcases hnz with ⟨x, hx⟩
  exact hstrong (n + 1) n (Nat.lt_succ_self n) m x hx

private theorem part1_strict_slope {R : Type} [CommRing R] (G : BigradedAlg R) (d : Nat)
    (hG : IsValidBigradedAlg G) (hd : 1 ≤ d)
    (hupper : ∀ n m, 1 ≤ n → d * n ≤ m → ¬ HasNonzeroPiece G n m)
    (hlower : ∀ n, 1 ≤ n → HasNonzeroPiece G n (d * n - 1)) :
    ¬ HasFinGenIrrelIdeal G := by
  intro hfg
  have hne : ∃ n m, 1 ≤ n ∧ HasNonzeroPiece G n m :=
    ⟨1, d * 1 - 1, Nat.le_refl 1, hlower 1 (Nat.le_refl 1)⟩
  rcases part1_slope_attainment G hG hfg hne with ⟨n0, m0, hn0, hnz0, hmax⟩
  have hm0_lt : m0 < d * n0 := by
    by_cases hge : d * n0 ≤ m0
    · exact absurd hnz0 (hupper n0 m0 hn0 hge)
    · omega
  have htest := hmax (n0 + 1) (d * (n0 + 1) - 1) (by omega) (hlower (n0 + 1) (by omega))
  have hmul_le : m0 * (n0 + 1) ≤ (d * n0 - 1) * (n0 + 1) :=
    Nat.mul_le_mul_right (n0 + 1) (by omega)
  have hchain : (d * (n0 + 1) - 1) * n0 ≤ (d * n0 - 1) * (n0 + 1) :=
    Nat.le_trans htest hmul_le
  have hdn0 : 1 ≤ d * n0 := Nat.mul_le_mul hd hn0
  have hlhs : (d * (n0 + 1) - 1) * n0 = d * n0 * n0 + (d - 1) * n0 := by
    have h1 : d * (n0 + 1) - 1 = d * n0 + (d - 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul]
  have hrhs : (d * n0 - 1) * (n0 + 1) + 1 = d * n0 * n0 + (d - 1) * n0 := by
    have h1 : (d * n0 - 1) * (n0 + 1) = (d * n0 - 1) * n0 + (d * n0 - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h2 : (d * n0 - 1) * n0 + n0 = d * n0 * n0 := by
      have : (d * n0 - 1 + 1) * n0 = d * n0 * n0 := by rw [Nat.sub_add_cancel hdn0]
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have h3 : (d - 1) * n0 + n0 = d * n0 := by
      have : (d - 1 + 1) * n0 = d * n0 := by rw [Nat.sub_add_cancel hd]
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  omega

-- ============================================================================
-- Section 2: Part 2 — Veronese Benchmarks (P^2, O(d)) at [1 : 0 : 0]
-- ============================================================================

private theorem binPolyMul_zero_right {R : Type} [CommRing R] {m1 m2 : Nat}
    (f : Fin (m1 + 1) → R) :
    binPolyMul f (fun _ : Fin (m2 + 1) => (0 : R)) = fun _ => 0 := by
  funext k
  unfold binPolyMul
  have hfold : ∀ (l : List Nat) (acc : R),
      l.foldl (fun a i =>
        if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
          a + f ⟨i, Nat.lt_succ_of_le h.1⟩ * (0 : R)
        else a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a t ih =>
        intro acc
        simp only [List.foldl_cons]
        split
        · rw [mul_zero, add_zero]; exact ih acc
        · exact ih acc
  exact hfold (List.range (m1 + 1)) 0

private theorem binPolyMul_zero_left {R : Type} [CommRing R] {m1 m2 : Nat}
    (g : Fin (m2 + 1) → R) :
    binPolyMul (fun _ : Fin (m1 + 1) => (0 : R)) g = fun _ => 0 := by
  funext k
  unfold binPolyMul
  have hfold : ∀ (l : List Nat) (acc : R),
      l.foldl (fun a i =>
        if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
          a + (0 : R) * g ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
        else a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a t ih =>
        intro acc
        simp only [List.foldl_cons]
        split
        · rw [zero_mul, add_zero]; exact ih acc
        · exact ih acc
  exact hfold (List.range (m1 + 1)) 0

private theorem veronese2_valid (R : Type) [CommRing R] (d : Nat) :
    IsValidBigradedAlg (veronese2GrAlg R d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m x
    change veronese2Add x (veronese2Zero R d n m) = x
    unfold veronese2Add veronese2Zero
    by_cases h : m ≤ d * n
    · simp only [h, ↓reduceDIte]
      have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : T),
          cast heq (cast heq.symm v) = v := by
        intro T heq v; cases heq; rfl
      have hcast2 : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : Veronese2Piece R d n m),
          cast heq.symm (cast heq v) = v := by
        intro T heq v; cases heq; rfl
      have heq : Veronese2Piece R d n m = (Fin (m + 1) → R) := by
        unfold Veronese2Piece; rw [if_pos h]
      have hfn : (fun k : Fin (m + 1) => cast heq x k + (0 : R)) = cast heq x := by
        funext k; exact add_zero _
      rw [hcast (Fin (m + 1) → R) heq (fun _ => (0 : R)), hfn, hcast2 (Fin (m + 1) → R) heq x]
    · exact eq_of_eq_punit (by unfold Veronese2Piece; rw [if_neg h]) _ _
  · intro n m x
    change veronese2Add (veronese2Zero R d n m) x = x
    unfold veronese2Add veronese2Zero
    by_cases h : m ≤ d * n
    · simp only [h, ↓reduceDIte]
      have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : T),
          cast heq (cast heq.symm v) = v := by
        intro T heq v; cases heq; rfl
      have hcast2 : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : Veronese2Piece R d n m),
          cast heq.symm (cast heq v) = v := by
        intro T heq v; cases heq; rfl
      have heq : Veronese2Piece R d n m = (Fin (m + 1) → R) := by
        unfold Veronese2Piece; rw [if_pos h]
      have hfn : (fun k : Fin (m + 1) => (0 : R) + cast heq x k) = cast heq x := by
        funext k; exact zero_add _
      rw [hcast (Fin (m + 1) → R) heq (fun _ => (0 : R)), hfn, hcast2 (Fin (m + 1) → R) heq x]
    · exact eq_of_eq_punit (by unfold Veronese2Piece; rw [if_neg h]) _ _
  · intro n1 m1 n2 m2 x
    change veronese2Mul x (veronese2Zero R d n2 m2) = veronese2Zero R d (n1 + n2) (m1 + m2)
    unfold veronese2Mul veronese2Zero
    by_cases h1 : m1 ≤ d * n1
    · by_cases h2 : m2 ≤ d * n2
      · have h12 : m1 + m2 ≤ d * (n1 + n2) := by
          rw [Nat.mul_add]; exact Nat.add_le_add h1 h2
        simp only [h1, h2, h12, ↓reduceDIte]
        have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n2 m2 = T) (v : T),
            cast heq (cast heq.symm v) = v := by
          intro T heq v; cases heq; rfl
        have heq2 : Veronese2Piece R d n2 m2 = (Fin (m2 + 1) → R) := by
          unfold Veronese2Piece; rw [if_pos h2]
        rw [hcast (Fin (m2 + 1) → R) heq2 (fun _ => (0 : R)), binPolyMul_zero_right]
      · rw [dif_pos h1, dif_neg h2]
    · rw [dif_neg h1]
  · intro n1 m1 n2 m2 y
    change veronese2Mul (veronese2Zero R d n1 m1) y = veronese2Zero R d (n1 + n2) (m1 + m2)
    unfold veronese2Mul veronese2Zero
    by_cases h1 : m1 ≤ d * n1
    · by_cases h2 : m2 ≤ d * n2
      · have h12 : m1 + m2 ≤ d * (n1 + n2) := by
          rw [Nat.mul_add]; exact Nat.add_le_add h1 h2
        simp only [h1, h2, h12, ↓reduceDIte]
        have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n1 m1 = T) (v : T),
            cast heq (cast heq.symm v) = v := by
          intro T heq v; cases heq; rfl
        have heq1 : Veronese2Piece R d n1 m1 = (Fin (m1 + 1) → R) := by
          unfold Veronese2Piece; rw [if_pos h1]
        rw [hcast (Fin (m1 + 1) → R) heq1 (fun _ => (0 : R)), binPolyMul_zero_left]
      · rw [dif_pos h1, dif_neg h2]
    · rw [dif_neg h1]
  · intro m x
    change x = veronese2Zero R d 0 (m + 1)
    unfold veronese2Zero
    have h0 : ¬ (m + 1 ≤ d * 0) := by rw [Nat.mul_zero]; omega
    simp only [h0, ↓reduceDIte]
    exact eq_of_eq_punit (by change Veronese2Piece R d 0 (m + 1) = PUnit; unfold Veronese2Piece; rw [if_neg h0]) _ _

private def binMonom {R : Type} [CommRing R] (m b : Nat) (c : R) : Fin (m + 1) → R :=
  fun k => if k.1 = b then c else 0

private theorem foldl_add_const {R : Type} [CommRing R] (l : List Nat) (F : Nat → R) (acc : R) :
    l.foldl (fun a i => a + F i) acc = acc + l.foldl (fun a i => a + F i) 0 := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, add_zero]
  | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (acc + F x), ih (F x), add_assoc]

private theorem foldl_single_hit {R : Type} [CommRing R] (l : List Nat) (F : Nat → R) (target : Nat)
    (hnodup : l.Nodup) (hzero : ∀ i ∈ l, i ≠ target → F i = 0) :
    l.foldl (fun a i => a + F i) 0 = if target ∈ l then F target else 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_const]
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hxs_nodup⟩
      have hzero_xs : ∀ i ∈ xs, i ≠ target → F i = 0 :=
        fun i hi => hzero i (List.mem_cons_of_mem x hi)
      rw [ih hxs_nodup hzero_xs]
      by_cases hxt : x = target
      · subst hxt
        simp only [List.mem_cons_self, ↓reduceIte, hx_not_mem, add_zero]
      · have hFx : F x = 0 := hzero x List.mem_cons_self hxt
        rw [hFx, zero_add]
        have hmem_iff : (target ∈ x :: xs) ↔ (target ∈ xs) := by
          constructor
          · intro hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact absurd rfl hxt
            · exact h
          · exact List.mem_cons_of_mem x
        by_cases ht : target ∈ xs
        · simp only [ht, hmem_iff.mpr ht, ↓reduceIte]
        · have hnt : target ∉ x :: xs := fun hm => ht (hmem_iff.mp hm)
          simp only [ht, hnt, ↓reduceIte]

private theorem binPolyMul_monom {R : Type} [CommRing R] {m1 m2 : Nat}
    (b1 b2 : Nat) (hb1 : b1 ≤ m1) (hb2 : b2 ≤ m2) (c : R) :
    binPolyMul (binMonom m1 b1 c) (binMonom m2 b2 (1 : R)) = binMonom (m1 + m2) (b1 + b2) c := by
  funext k
  unfold binPolyMul
  let F : Nat → R := fun i =>
    if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
      binMonom m1 b1 c ⟨i, Nat.lt_succ_of_le h.1⟩ *
      binMonom m2 b2 (1 : R) ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
    else 0
  have hstep_eq : (List.range (m1 + 1)).foldl
      (fun acc i =>
        if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
          acc + binMonom m1 b1 c ⟨i, Nat.lt_succ_of_le h.1⟩ *
            binMonom m2 b2 (1 : R) ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
        else acc) 0 = (List.range (m1 + 1)).foldl (fun acc i => acc + F i) 0 := by
    have hgen : ∀ (l : List Nat) (acc : R),
        l.foldl (fun a i =>
          if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
            a + binMonom m1 b1 c ⟨i, Nat.lt_succ_of_le h.1⟩ *
              binMonom m2 b2 (1 : R) ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
          else a) acc = l.foldl (fun a i => a + F i) acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons a t ih =>
          intro acc
          simp only [List.foldl_cons]
          dsimp only [F]
          split
          · exact ih _
          · rw [add_zero]; exact ih _
    exact hgen (List.range (m1 + 1)) 0
  rw [hstep_eq]
  have hzero : ∀ i ∈ List.range (m1 + 1), i ≠ b1 → F i = 0 := by
    intro i _ hne
    dsimp only [F]
    split
    · unfold binMonom
      simp only [hne, ↓reduceIte, zero_mul]
    · rfl
  rw [foldl_single_hit (List.range (m1 + 1)) F b1 List.nodup_range hzero]
  have hb1_mem : b1 ∈ List.range (m1 + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hb1)
  simp only [hb1_mem, ↓reduceIte]
  dsimp only [F]
  unfold binMonom
  by_cases hk : k.1 = b1 + b2
  · have hcond : b1 ≤ m1 ∧ b1 ≤ k.1 ∧ k.1 - b1 ≤ m2 := by omega
    have hsub : k.1 - b1 = b2 := by omega
    rw [dif_pos hcond, if_pos rfl, if_pos hsub, if_pos hk, mul_one]
  · simp only [hk, ↓reduceIte]
    split
    · rename_i hcond
      have hne2 : k.1 - b1 ≠ b2 := by omega
      simp only [↓reduceIte, hne2, mul_zero]
    · rfl

private theorem veronese2_add_assoc {R : Type} [CommRing R] {d n m : Nat}
    (x y z : Veronese2Piece R d n m) :
    veronese2Add (veronese2Add x y) z = veronese2Add x (veronese2Add y z) := by
  unfold veronese2Add
  by_cases h : m ≤ d * n
  · simp only [h, ↓reduceDIte]
    have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : T),
        cast heq (cast heq.symm v) = v := by
      intro T heq v; cases heq; rfl
    have heq : Veronese2Piece R d n m = (Fin (m + 1) → R) := by
      unfold Veronese2Piece; rw [if_pos h]
    rw [hcast _ heq, hcast _ heq]
    congr 1
    funext k
    exact add_assoc _ _ _
  · simp only [h, ↓reduceDIte]

private theorem veronese2_add_comm {R : Type} [CommRing R] {d n m : Nat}
    (x y : Veronese2Piece R d n m) :
    veronese2Add x y = veronese2Add y x := by
  unfold veronese2Add
  by_cases h : m ≤ d * n
  · simp only [h, ↓reduceDIte]
    congr 1
    funext k
    exact add_comm _ _
  · simp only [h, ↓reduceDIte]

private theorem binPolyMul_add_left {R : Type} [CommRing R] {m1 m2 : Nat}
    (f1 f2 : Fin (m1 + 1) → R) (g : Fin (m2 + 1) → R) :
    binPolyMul (fun k => f1 k + f2 k) g = fun k => binPolyMul f1 g k + binPolyMul f2 g k := by
  funext k
  unfold binPolyMul
  have hgen : ∀ (l : List Nat) (a1 a2 : R),
      l.foldl (fun acc i =>
        if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
          acc + (f1 ⟨i, Nat.lt_succ_of_le h.1⟩ + f2 ⟨i, Nat.lt_succ_of_le h.1⟩) *
            g ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
        else acc) (a1 + a2) =
      l.foldl (fun acc i =>
        if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
          acc + f1 ⟨i, Nat.lt_succ_of_le h.1⟩ * g ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
        else acc) a1 +
      l.foldl (fun acc i =>
        if h : i ≤ m1 ∧ i ≤ k.1 ∧ k.1 - i ≤ m2 then
          acc + f2 ⟨i, Nat.lt_succ_of_le h.1⟩ * g ⟨k.1 - i, Nat.lt_succ_of_le h.2.2⟩
        else acc) a2 := by
    intro l
    induction l with
    | nil => intro a1 a2; rfl
    | cons x xs ih =>
        intro a1 a2
        simp only [List.foldl_cons]
        split
        · rename_i h
          rw [add_mul]
          have hre : a1 + a2 + (f1 ⟨x, Nat.lt_succ_of_le h.1⟩ * g ⟨k.1 - x, Nat.lt_succ_of_le h.2.2⟩ +
              f2 ⟨x, Nat.lt_succ_of_le h.1⟩ * g ⟨k.1 - x, Nat.lt_succ_of_le h.2.2⟩) =
              (a1 + f1 ⟨x, Nat.lt_succ_of_le h.1⟩ * g ⟨k.1 - x, Nat.lt_succ_of_le h.2.2⟩) +
              (a2 + f2 ⟨x, Nat.lt_succ_of_le h.1⟩ * g ⟨k.1 - x, Nat.lt_succ_of_le h.2.2⟩) := by
            rw [add_assoc, ← add_assoc a2, add_comm a2, add_assoc, ← add_assoc]
          rw [hre]
          exact ih _ _
        · exact ih a1 a2
  have h0 := hgen (List.range (m1 + 1)) 0 0
  rw [add_zero] at h0
  exact h0

private theorem veronese2_mul_add_left {R : Type} [CommRing R] {d n1 m1 n2 m2 : Nat}
    (x1 x2 : Veronese2Piece R d n1 m1) (y : Veronese2Piece R d n2 m2) :
    veronese2Mul (veronese2Add x1 x2) y = veronese2Add (veronese2Mul x1 y) (veronese2Mul x2 y) := by
  unfold veronese2Mul veronese2Add
  by_cases h1 : m1 ≤ d * n1
  · by_cases h2 : m2 ≤ d * n2
    · have h12 : m1 + m2 ≤ d * (n1 + n2) := by rw [Nat.mul_add]; exact Nat.add_le_add h1 h2
      simp only [h1, h2, h12, ↓reduceDIte]
      have hcast : ∀ (n m : Nat) (T : Type) (heq : Veronese2Piece R d n m = T) (v : T),
          cast heq (cast heq.symm v) = v := by
        intro _ _ T heq v; cases heq; rfl
      have heq1 : Veronese2Piece R d n1 m1 = (Fin (m1 + 1) → R) := by
        unfold Veronese2Piece; rw [if_pos h1]
      have heq12 : Veronese2Piece R d (n1 + n2) (m1 + m2) = (Fin (m1 + m2 + 1) → R) := by
        unfold Veronese2Piece; rw [if_pos h12]
      rw [hcast n1 m1 _ heq1, hcast (n1 + n2) (m1 + m2) _ heq12,
          hcast (n1 + n2) (m1 + m2) _ heq12, binPolyMul_add_left]
    · simp only [h1, h2, ↓reduceDIte]
      have hV := veronese2_valid R d
      exact (hV.1 _).symm
  · simp only [h1, ↓reduceDIte]
    have hV := veronese2_valid R d
    exact (hV.1 _).symm

private theorem inHomogIdeal_veronese2_add {R : Type} [CommRing R] (d : Nat)
    (gens : List (Σ p : Nat × Nat, (veronese2GrAlg R d).Piece p.1 p.2))
    {n m : Nat} {x y : Veronese2Piece R d n m}
    (hx : InHomogIdeal (veronese2GrAlg R d) gens n m x)
    (hy : InHomogIdeal (veronese2GrAlg R d) gens n m y) :
    InHomogIdeal (veronese2GrAlg R d) gens n m (veronese2Add x y) := by
  induction gens generalizing x y with
  | nil =>
      change x = veronese2Zero R d n m at hx
      change y = veronese2Zero R d n m at hy
      subst hx; subst hy
      exact (veronese2_valid R d).1 _
  | cons entry rest ih =>
      rcases entry with ⟨⟨ng, mg⟩, g⟩
      let g' : Veronese2Piece R d ng mg := g
      rcases hx with hx_rest | ⟨n1, m1, hn1, hm1, c1, r1, hr1, hx_eq⟩
      · rcases hy with hy_rest | ⟨n2, m2, hn2, hm2, c2, r2, hr2, hy_eq⟩
        · exact Or.inl (ih hx_rest hy_rest)
        · subst hn2; subst hm2
          let c2' : Veronese2Piece R d n2 m2 := c2
          let r2' : Veronese2Piece R d (n2 + ng) (m2 + mg) := r2
          have hy' : y = veronese2Add (veronese2Mul c2' g') r2' := hy_eq
          right
          refine ⟨n2, m2, rfl, rfl, c2, veronese2Add x r2', ih hx_rest hr2, ?_⟩
          change veronese2Add x y = veronese2Add (veronese2Mul c2' g') (veronese2Add x r2')
          rw [hy', ← veronese2_add_assoc, veronese2_add_comm x (veronese2Mul c2' g'), veronese2_add_assoc]
      · subst hn1; subst hm1
        let c1' : Veronese2Piece R d n1 m1 := c1
        let r1' : Veronese2Piece R d (n1 + ng) (m1 + mg) := r1
        have hx' : x = veronese2Add (veronese2Mul c1' g') r1' := hx_eq
        rcases hy with hy_rest | ⟨n2, m2, hn2, hm2, c2, r2, hr2, hy_eq⟩
        · right
          refine ⟨n1, m1, rfl, rfl, c1, veronese2Add r1' y, ih hr1 hy_rest, ?_⟩
          change veronese2Add x y = veronese2Add (veronese2Mul c1' g') (veronese2Add r1' y)
          rw [hx', veronese2_add_assoc]
        · have hn_eq : n2 = n1 := by omega
          have hm_eq : m2 = m1 := by omega
          cases hn_eq; cases hm_eq
          let c2' : Veronese2Piece R d n1 m1 := c2
          let r2' : Veronese2Piece R d (n1 + ng) (m1 + mg) := r2
          have hy' : y = veronese2Add (veronese2Mul c2' g') r2' := hy_eq
          right
          refine ⟨n1, m1, rfl, rfl, veronese2Add c1' c2', veronese2Add r1' r2', ih hr1 hr2, ?_⟩
          change veronese2Add x y = veronese2Add (veronese2Mul (veronese2Add c1' c2') g') (veronese2Add r1' r2')
          rw [hx', hy', veronese2_mul_add_left]
          rw [veronese2_add_assoc, ← veronese2_add_assoc r1', veronese2_add_comm r1' (veronese2Mul c2' g'),
              veronese2_add_assoc (veronese2Mul c2' g'), ← veronese2_add_assoc]

private def mkVeronese2Piece {R : Type} [CommRing R] (d n m : Nat) (h : m ≤ d * n)
    (f : Fin (m + 1) → R) : Veronese2Piece R d n m :=
  cast (by unfold Veronese2Piece; rw [if_pos h]) f

private theorem mkVeronese2Piece_cast {R : Type} [CommRing R] (d : Nat)
    {n1 m1 n2 m2 : Nat} (hn : n1 = n2) (hm : m1 = m2)
    (h1 : m1 ≤ d * n1) (h2 : m2 ≤ d * n2) (b1 b2 : Nat) (hb : b1 = b2) (c : R) :
    (hn ▸ hm ▸ (mkVeronese2Piece d n1 m1 h1 (binMonom m1 b1 c) : (veronese2GrAlg R d).Piece n1 m1)) =
    mkVeronese2Piece d n2 m2 h2 (binMonom m2 b2 c) := by
  cases hn; cases hm; cases hb; rfl

private theorem mkVeronese2Piece_add {R : Type} [CommRing R] (d n m : Nat) (h : m ≤ d * n)
    (f g : Fin (m + 1) → R) :
    veronese2Add (mkVeronese2Piece d n m h f) (mkVeronese2Piece d n m h g) =
    mkVeronese2Piece d n m h (fun k => f k + g k) := by
  unfold veronese2Add mkVeronese2Piece
  simp only [h, ↓reduceDIte]
  have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : T),
      cast heq (cast heq.symm v) = v := by
    intro T heq v; cases heq; rfl
  have heq : Veronese2Piece R d n m = (Fin (m + 1) → R) := by
    unfold Veronese2Piece; rw [if_pos h]
  rw [hcast _ heq f, hcast _ heq g]

private theorem mkVeronese2Piece_mul {R : Type} [CommRing R] (d n1 m1 n2 m2 : Nat)
    (h1 : m1 ≤ d * n1) (h2 : m2 ≤ d * n2) (h12 : m1 + m2 ≤ d * (n1 + n2))
    (f : Fin (m1 + 1) → R) (g : Fin (m2 + 1) → R) :
    veronese2Mul (mkVeronese2Piece d n1 m1 h1 f) (mkVeronese2Piece d n2 m2 h2 g) =
    mkVeronese2Piece d (n1 + n2) (m1 + m2) h12 (binPolyMul f g) := by
  unfold veronese2Mul mkVeronese2Piece
  simp only [h1, h2, h12, ↓reduceDIte]
  have hcast : ∀ (n m : Nat) (T : Type) (heq : Veronese2Piece R d n m = T) (v : T),
      cast heq (cast heq.symm v) = v := by
    intro _ _ T heq v; cases heq; rfl
  have heq1 : Veronese2Piece R d n1 m1 = (Fin (m1 + 1) → R) := by
    unfold Veronese2Piece; rw [if_pos h1]
  have heq2 : Veronese2Piece R d n2 m2 = (Fin (m2 + 1) → R) := by
    unfold Veronese2Piece; rw [if_pos h2]
  rw [hcast n1 m1 _ heq1 f, hcast n2 m2 _ heq2 g]

private theorem mkVeronese2Piece_ne_zero {R : Type} [CommRing R] (d n m : Nat) (h : m ≤ d * n)
    (f : Fin (m + 1) → R) (k : Fin (m + 1)) (hk : f k ≠ 0) :
    mkVeronese2Piece d n m h f ≠ veronese2Zero R d n m := by
  intro heq
  unfold mkVeronese2Piece veronese2Zero at heq
  simp only [h, ↓reduceDIte] at heq
  have hcast_inj : ∀ (T : Type) (he : Veronese2Piece R d n m = T) (u v : T),
      cast he.symm u = cast he.symm v → u = v := by
    intro T he u v huv; cases he; exact huv
  have hfn := hcast_inj (Fin (m + 1) → R) (by unfold Veronese2Piece; rw [if_pos h]) f (fun _ => 0) heq
  exact hk (congrFun hfn k)

private def veronese2Gens (R : Type) [CommRing R] (d : Nat) :
    List (Σ p : Nat × Nat, (veronese2GrAlg R d).Piece p.1 p.2) :=
  (List.range (d + 1)).flatMap (fun mg =>
    (List.range (mg + 1)).map (fun bg =>
      if h : mg ≤ d * 1 then
        ⟨(1, mg), mkVeronese2Piece d 1 mg h (binMonom mg bg 1)⟩
      else
        ⟨(1, mg), veronese2Zero R d 1 mg⟩))

private theorem veronese2_fingen (R : Type) [CommRing R] (d : Nat)
    (h10 : (1 : R) ≠ 0) :
    HasFinGenIrrelIdeal (veronese2GrAlg R d) := by
  refine ⟨veronese2Gens R d, ?_, ?_⟩
  · intro entry hmem
    unfold veronese2Gens at hmem
    rcases List.mem_flatMap.mp hmem with ⟨mg, hmg, hmem2⟩
    rcases List.mem_map.mp hmem2 with ⟨bg, hbg, rfl⟩
    have hmg_le : mg ≤ d * 1 := by rw [Nat.mul_one]; exact Nat.lt_succ_iff.mp (List.mem_range.mp hmg)
    have hbg_le : bg ≤ mg := Nat.lt_succ_iff.mp (List.mem_range.mp hbg)
    rw [dif_pos hmg_le]
    refine ⟨Nat.le_refl 1, ?_⟩
    apply mkVeronese2Piece_ne_zero (R := R) d 1 mg hmg_le (binMonom mg bg 1) ⟨bg, Nat.lt_succ_of_le hbg_le⟩
    unfold binMonom
    simp only [↓reduceIte]
    exact h10
  · intro n m hn x
    by_cases hm : m ≤ d * n
    · have hx_repr : ∃ f : Fin (m + 1) → R, x = mkVeronese2Piece d n m hm f := by
        refine ⟨cast (by change Veronese2Piece R d n m = _; unfold Veronese2Piece; rw [if_pos hm]) x, ?_⟩
        unfold mkVeronese2Piece
        have hcast : ∀ (T : Type) (heq : Veronese2Piece R d n m = T) (v : Veronese2Piece R d n m),
            v = cast heq.symm (cast heq v) := by
          intro T heq v; cases heq; rfl
        exact hcast _ (by unfold Veronese2Piece; rw [if_pos hm]) x
      rcases hx_repr with ⟨f, rfl⟩
      have hmonom_in : ∀ (b : Nat) (hb : b ≤ m) (c : R),
          InHomogIdeal (veronese2GrAlg R d) (veronese2Gens R d) n m
            (mkVeronese2Piece d n m hm (binMonom m b c)) := by
        intro b hb c
        let bg := min b d
        let cg := min (m - b) (d - bg)
        let mg := bg + cg
        have hbg_le_mg : bg ≤ mg := Nat.le_add_right bg cg
        have hmg_le_d : mg ≤ d := by dsimp only [mg, bg, cg]; omega
        have hmg_le_d1 : mg ≤ d * 1 := by rw [Nat.mul_one]; exact hmg_le_d
        have hmg_le_m : mg ≤ m := by dsimp only [mg, bg, cg]; omega
        have hbg_le_b : bg ≤ b := Nat.min_le_left b d
        let n' := n - 1
        let m' := m - mg
        let b' := b - bg
        have hn' : n' + 1 = n := Nat.sub_add_cancel hn
        have hm' : m' + mg = m := Nat.sub_add_cancel hmg_le_m
        have hb' : b' + bg = b := Nat.sub_add_cancel hbg_le_b
        have hb'_le : b' ≤ m' := by dsimp only [b', m', mg, bg, cg]; omega
        have hm'_le : m' ≤ d * n' := by
          have hdn : d * n = d * n' + d := by
            conv => lhs; rw [← hn', Nat.mul_add, Nat.mul_one]
          by_cases hmg_eq : mg = d
          · dsimp only [m']; omega
          · have hbg_eq : bg = b := by dsimp only [mg, bg, cg] at hmg_eq ⊢; omega
            have hcg_eq : cg = m - b := by dsimp only [mg, bg, cg] at hmg_eq ⊢; omega
            have hm'_zero : m' = 0 := by dsimp only [m', mg]; omega
            rw [hm'_zero]; exact Nat.zero_le _
        have hgen_mem : (⟨(1, mg), mkVeronese2Piece d 1 mg hmg_le_d1 (binMonom mg bg 1)⟩ :
            Σ p : Nat × Nat, (veronese2GrAlg R d).Piece p.1 p.2) ∈ veronese2Gens R d := by
          unfold veronese2Gens
          refine List.mem_flatMap.mpr ⟨mg, List.mem_range.mpr (Nat.lt_succ_of_le hmg_le_d), ?_⟩
          refine List.mem_map.mpr ⟨bg, List.mem_range.mpr (Nat.lt_succ_of_le hbg_le_mg), ?_⟩
          simp only [hmg_le_d1, ↓reduceDIte]
        have hmul_in := inHomogIdeal_mem_mul (veronese2GrAlg R d) (veronese2_valid R d)
          (veronese2Gens R d) ⟨(1, mg), mkVeronese2Piece d 1 mg hmg_le_d1 (binMonom mg bg 1)⟩
          hgen_mem n' m' n m hn' hm' (mkVeronese2Piece d n' m' hm'_le (binMonom m' b' c))
        have hm12 : m' + mg ≤ d * (n' + 1) := by rw [hn', hm']; exact hm
        have hmul_eq : (veronese2GrAlg R d).mul
            (mkVeronese2Piece d n' m' hm'_le (binMonom m' b' c))
            (mkVeronese2Piece d 1 mg hmg_le_d1 (binMonom mg bg 1)) =
            mkVeronese2Piece d (n' + 1) (m' + mg) hm12 (binMonom (m' + mg) (b' + bg) c) := by
          change veronese2Mul _ _ = _
          rw [mkVeronese2Piece_mul d n' m' 1 mg hm'_le hmg_le_d1 hm12,
              binPolyMul_monom b' bg hb'_le hbg_le_mg c]
        rw [hmul_eq] at hmul_in
        have hcast_eq := mkVeronese2Piece_cast (R := R) d hn' hm' hm12 hm (b' + bg) b hb' c
        exact hcast_eq ▸ hmul_in
      -- Express f as a finite sum of monomials by induction on k <= m + 1
      have htrunc : ∀ (k : Nat), k ≤ m + 1 →
          InHomogIdeal (veronese2GrAlg R d) (veronese2Gens R d) n m
            (mkVeronese2Piece d n m hm (fun j => if j.1 < k then f j else 0)) := by
        intro k
        induction k with
        | zero =>
            intro _
            have hzero_fn : (fun j : Fin (m + 1) => if j.1 < 0 then f j else 0) = fun _ => 0 := by
              funext j; simp only [Nat.not_lt_zero, ↓reduceIte]
            rw [hzero_fn]
            have hz : mkVeronese2Piece d n m hm (fun _ => 0) = veronese2Zero R d n m := by
              unfold mkVeronese2Piece veronese2Zero; simp only [hm, ↓reduceDIte]
            rw [hz]
            exact inHomogIdeal_zero (veronese2GrAlg R d) (veronese2Gens R d) n m
        | succ k' ih =>
            intro hk
            have hk'_le : k' ≤ m := by omega
            have hprev := ih (by omega)
            have hcur := hmonom_in k' hk'_le (f ⟨k', Nat.lt_succ_of_le hk'_le⟩)
            have hsum := inHomogIdeal_veronese2_add d (veronese2Gens R d) hprev hcur
            rw [mkVeronese2Piece_add] at hsum
            have hfn_eq : (fun j : Fin (m + 1) =>
                (if j.1 < k' then f j else 0) + binMonom m k' (f ⟨k', Nat.lt_succ_of_le hk'_le⟩) j) =
                (fun j : Fin (m + 1) => if j.1 < k' + 1 then f j else 0) := by
              funext j
              unfold binMonom
              by_cases hlt : j.1 < k'
              · have hne : j.1 ≠ k' := by omega
                have hlt1 : j.1 < k' + 1 := by omega
                simp only [hlt, hne, hlt1, ↓reduceIte, add_zero]
              · by_cases heq : j.1 = k'
                · have hlt1 : j.1 < k' + 1 := by omega
                  rw [if_neg hlt, if_pos heq, if_pos hlt1, zero_add]
                  have hj_eq : (⟨k', Nat.lt_succ_of_le hk'_le⟩ : Fin (m + 1)) = j := Fin.ext heq.symm
                  rw [hj_eq]
                · have hnot1 : ¬ (j.1 < k' + 1) := by omega
                  simp only [hlt, heq, hnot1, ↓reduceIte, add_zero]
            rw [hfn_eq] at hsum
            exact hsum
      have hfull := htrunc (m + 1) (Nat.le_refl (m + 1))
      have hfull_eq : (fun j : Fin (m + 1) => if j.1 < m + 1 then f j else 0) = f := by
        funext j; simp only [j.2, ↓reduceIte]
      rw [hfull_eq] at hfull
      exact hfull
    · have hx_zero : x = veronese2Zero R d n m :=
        eq_of_eq_punit (by change Veronese2Piece R d n m = PUnit; unfold Veronese2Piece; rw [if_neg hm]) _ _
      rw [hx_zero]
      exact inHomogIdeal_zero (veronese2GrAlg R d) (veronese2Gens R d) n m

private theorem part2_veronese (R : Type) [CommRing R] (d : Nat)
    (h10 : (1 : R) ≠ 0) :
    IsValidBigradedAlg (veronese2GrAlg R d) ∧
    HasFinGenIrrelIdeal (veronese2GrAlg R d) ∧
    (d = 1 → ∀ n m, 1 ≤ n → HasNonzeroPiece (veronese2GrAlg R 1) n m → m ≤ n) ∧
    (2 ≤ d → HasNonzeroPiece (veronese2GrAlg R d) 1 2 ∧
      ∀ n1 n2 : Nat, 1 ≤ n1 → 1 ≤ n2 → n1 + n2 ≠ 1) := by
  refine ⟨veronese2_valid R d, veronese2_fingen R d h10, ?_, ?_⟩
  · intro _ n m _ hnz
    rcases hnz with ⟨x, hx⟩
    by_cases hle : m ≤ 1 * n
    · omega
    · exfalso
      apply hx
      exact eq_of_eq_punit (by change Veronese2Piece R 1 n m = _; unfold Veronese2Piece; rw [if_neg hle]) _ _
  · intro hd2
    refine ⟨?_, fun n1 n2 h1 h2 => by omega⟩
    have h2_le : 2 ≤ d * 1 := by rw [Nat.mul_one]; exact hd2
    refine ⟨mkVeronese2Piece d 1 2 h2_le (binMonom 2 2 1), ?_⟩
    apply mkVeronese2Piece_ne_zero d 1 2 h2_le (binMonom 2 2 1) ⟨2, by omega⟩
    unfold binMonom
    simp only [↓reduceIte]
    exact h10

-- ============================================================================
-- Section 3: Part 3 — Exact Rees Elliptic Curve Dichotomy
-- ============================================================================

private theorem part3_dim_equiv (d r n m : Nat) :
    (ellipticGrDim d r n m = 1 ↔ ellipticSupportBool d r n m = true) ∧
    (ellipticGrDim d r n m = 0 ↔ ellipticSupportBool d r n m = false) := by
  have hval : ellipticGrDim d r n m = if ellipticSupportBool d r n m = true then 1 else 0 := by
    unfold ellipticGrDim ellipticH0 ellipticSupportBool
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, true_or, and_true]
      by_cases hm0 : m = 0
      · subst hm0; simp only [↓reduceIte, decide_true]; rfl
      · simp only [hm0, ↓reduceIte, decide_false, Bool.false_eq_true]
        have hne1 : m + 1 ≠ 0 := by omega
        simp only [hne1, ↓reduceIte]
    · simp only [hn0, ↓reduceIte, false_or]
      by_cases hlt2 : m + 2 ≤ d * n
      · have h1 : m < d * n := by omega
        have h2 : m + 1 < d * n := by omega
        simp only [hlt2, h1, h2, ↓reduceIte]
        omega
      · simp only [hlt2, ↓reduceIte]
        by_cases heq1 : m + 1 = d * n
        · have h1 : m < d * n := by omega
          have h2 : ¬ (m + 1 < d * n) := by omega
          rw [if_pos h1, if_neg h2, if_pos heq1]
          by_cases htriv : 1 ≤ r ∧ r ∣ n
          · have hnot : ¬ (r = 0 ∨ ¬ (r ∣ n)) := by
              intro h
              rcases h with rfl | hnd
              · exact absurd htriv.1 (by omega)
              · exact hnd htriv.2
            rw [if_pos ⟨heq1, htriv⟩, decide_eq_false hnot, if_neg Bool.false_ne_true]
            omega
          · have hpos : r = 0 ∨ ¬ (r ∣ n) := by
              by_cases hr0 : r = 0
              · exact Or.inl hr0
              · exact Or.inr (fun hdvd => htriv ⟨by omega, hdvd⟩)
            rw [if_neg (fun h => htriv h.2), decide_eq_true hpos, if_pos rfl]
            omega
        · rw [if_neg heq1]
          by_cases heq0 : m = d * n
          · have h1 : ¬ (m < d * n) := by omega
            have h2 : ¬ (m + 1 < d * n) := by omega
            rw [if_neg h1, if_neg h2, if_pos heq0]
            by_cases htriv : 1 ≤ r ∧ r ∣ n
            · rw [if_pos ⟨heq0, htriv⟩, if_neg (fun h => heq1 h.1), decide_eq_true htriv, if_pos rfl]
            · rw [if_neg (fun h => htriv h.2), if_neg (fun h => heq1 h.1), decide_eq_false htriv, if_neg Bool.false_ne_true]
          · have h1 : ¬ (m < d * n) := by omega
            have h2 : ¬ (m + 1 < d * n) := by omega
            rw [if_neg h1, if_neg h2, if_neg (fun h => heq0 h.1), if_neg (fun h => heq1 h.1),
                if_neg heq0, if_neg Bool.false_ne_true]
  constructor
  · rw [hval]
    cases hb : ellipticSupportBool d r n m
    · simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> (intro h; cases h)
    · simp only [↓reduceIte]
  · rw [hval]
    cases hb : ellipticSupportBool d r n m
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, Bool.true_eq_false]; constructor <;> (intro h; cases h)

private theorem ellipticSupportBool_add (d r n1 m1 n2 m2 : Nat)
    (h1 : ellipticSupportBool d r n1 m1 = true)
    (h2 : ellipticSupportBool d r n2 m2 = true) :
    ellipticSupportBool d r (n1 + n2) (m1 + m2) = true := by
  unfold ellipticSupportBool at h1 h2 ⊢
  by_cases hn1 : n1 = 0
  · subst hn1
    simp only [↓reduceIte, decide_eq_true_eq] at h1
    subst h1
    simp only [Nat.zero_add]
    exact h2
  · by_cases hn2 : n2 = 0
    · subst hn2
      simp only [↓reduceIte, decide_eq_true_eq] at h2
      subst h2
      simp only [Nat.add_zero]
      exact h1
    · have hn12 : n1 + n2 ≠ 0 := by omega
      simp only [hn1, ↓reduceIte] at h1
      simp only [hn2, ↓reduceIte] at h2
      simp only [hn12, ↓reduceIte]
      have hle1 : m1 ≤ d * n1 := by
        split at h1
        · omega
        · split at h1
          · omega
          · split at h1
            · omega
            · cases h1
      have hle2 : m2 ≤ d * n2 := by
        split at h2
        · omega
        · split at h2
          · omega
          · split at h2
            · omega
            · cases h2
      have hdist : d * (n1 + n2) = d * n1 + d * n2 := Nat.mul_add d n1 n2
      by_cases hlt2 : m1 + m2 + 2 ≤ d * (n1 + n2)
      · simp only [hlt2, ↓reduceIte]
      · simp only [hlt2, ↓reduceIte]
        by_cases heq1 : m1 + m2 + 1 = d * (n1 + n2)
        · simp only [heq1, ↓reduceIte, decide_eq_true_eq]
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · right
            intro hdvd
            have hcases : (m1 = d * n1 ∧ m2 + 1 = d * n2) ∨ (m1 + 1 = d * n1 ∧ m2 = d * n2) := by
              omega
            rcases hcases with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
            · have h1a : ¬ (m1 + 2 ≤ d * n1) := by omega
              have h1b : ¬ (m1 + 1 = d * n1) := by omega
              rw [if_neg h1a, if_neg h1b, if_pos hm1, decide_eq_true_eq] at h1
              have h2a : ¬ (m2 + 2 ≤ d * n2) := by omega
              rw [if_neg h2a, if_pos hm2, decide_eq_true_eq] at h2
              rcases h2 with rfl | hndvd2
              · exact hr0 rfl
              · exact hndvd2 ((Nat.dvd_add_right h1.2).mp hdvd)
            · have h2a : ¬ (m2 + 2 ≤ d * n2) := by omega
              have h2b : ¬ (m2 + 1 = d * n2) := by omega
              rw [if_neg h2a, if_neg h2b, if_pos hm2, decide_eq_true_eq] at h2
              have h1a : ¬ (m1 + 2 ≤ d * n1) := by omega
              rw [if_neg h1a, if_pos hm1, decide_eq_true_eq] at h1
              rcases h1 with rfl | hndvd1
              · exact hr0 rfl
              · exact hndvd1 ((Nat.dvd_add_left h2.2).mp hdvd)
        · simp only [heq1, ↓reduceIte]
          have heq0 : m1 + m2 = d * (n1 + n2) := by omega
          simp only [heq0, ↓reduceIte, decide_eq_true_eq]
          have hm1 : m1 = d * n1 := by omega
          have hm2 : m2 = d * n2 := by omega
          have h1a : ¬ (m1 + 2 ≤ d * n1) := by omega
          have h1b : ¬ (m1 + 1 = d * n1) := by omega
          rw [if_neg h1a, if_neg h1b, if_pos hm1, decide_eq_true_eq] at h1
          have h2a : ¬ (m2 + 2 ≤ d * n2) := by omega
          have h2b : ¬ (m2 + 1 = d * n2) := by omega
          rw [if_neg h2a, if_neg h2b, if_pos hm2, decide_eq_true_eq] at h2
          exact ⟨h1.1, Nat.dvd_add h1.2 h2.2⟩

private theorem reesElliptic_valid (R : Type) [CommRing R] (d r : Nat) :
    IsValidBigradedAlg (reesEllipticGrAlg R d r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m x
    change reesEllipticAdd x (reesEllipticZero R d r n m) = x
    unfold reesEllipticAdd reesEllipticZero
    by_cases h : ellipticSupportBool d r n m = true
    · simp only [h, ↓reduceDIte]
      have hcast : ∀ (T : Type) (heq : ReesEllipticPiece R d r n m = T) (v : T),
          cast heq (cast heq.symm v) = v := by
        intro T heq v; cases heq; rfl
      have hcast2 : ∀ (T : Type) (heq : ReesEllipticPiece R d r n m = T) (v : ReesEllipticPiece R d r n m),
          cast heq.symm (cast heq v) = v := by
        intro T heq v; cases heq; rfl
      have heq : ReesEllipticPiece R d r n m = R := by unfold ReesEllipticPiece; rw [if_pos h]
      rw [hcast R heq (0 : R), add_zero, hcast2 R heq x]
    · exact eq_of_eq_punit (by unfold ReesEllipticPiece; rw [if_neg h]) _ _
  · intro n m x
    change reesEllipticAdd (reesEllipticZero R d r n m) x = x
    unfold reesEllipticAdd reesEllipticZero
    by_cases h : ellipticSupportBool d r n m = true
    · simp only [h, ↓reduceDIte]
      have hcast : ∀ (T : Type) (heq : ReesEllipticPiece R d r n m = T) (v : T),
          cast heq (cast heq.symm v) = v := by
        intro T heq v; cases heq; rfl
      have hcast2 : ∀ (T : Type) (heq : ReesEllipticPiece R d r n m = T) (v : ReesEllipticPiece R d r n m),
          cast heq.symm (cast heq v) = v := by
        intro T heq v; cases heq; rfl
      have heq : ReesEllipticPiece R d r n m = R := by unfold ReesEllipticPiece; rw [if_pos h]
      rw [hcast R heq (0 : R), zero_add, hcast2 R heq x]
    · exact eq_of_eq_punit (by unfold ReesEllipticPiece; rw [if_neg h]) _ _
  · intro n1 m1 n2 m2 x
    change reesEllipticMul x (reesEllipticZero R d r n2 m2) = reesEllipticZero R d r (n1 + n2) (m1 + m2)
    unfold reesEllipticMul reesEllipticZero
    by_cases h1 : ellipticSupportBool d r n1 m1 = true
    · by_cases h2 : ellipticSupportBool d r n2 m2 = true
      · have h12 := ellipticSupportBool_add d r n1 m1 n2 m2 h1 h2
        simp only [h1, h2, h12, ↓reduceDIte]
        have hcast : ∀ (T : Type) (heq : ReesEllipticPiece R d r n2 m2 = T) (v : T),
            cast heq (cast heq.symm v) = v := by
          intro T heq v; cases heq; rfl
        have heq2 : ReesEllipticPiece R d r n2 m2 = R := by unfold ReesEllipticPiece; rw [if_pos h2]
        rw [hcast R heq2 (0 : R), mul_zero]
      · rw [dif_pos h1, dif_neg h2]
    · rw [dif_neg h1]
  · intro n1 m1 n2 m2 y
    change reesEllipticMul (reesEllipticZero R d r n1 m1) y = reesEllipticZero R d r (n1 + n2) (m1 + m2)
    unfold reesEllipticMul reesEllipticZero
    by_cases h1 : ellipticSupportBool d r n1 m1 = true
    · by_cases h2 : ellipticSupportBool d r n2 m2 = true
      · have h12 := ellipticSupportBool_add d r n1 m1 n2 m2 h1 h2
        simp only [h1, h2, h12, ↓reduceDIte]
        have hcast : ∀ (T : Type) (heq : ReesEllipticPiece R d r n1 m1 = T) (v : T),
            cast heq (cast heq.symm v) = v := by
          intro T heq v; cases heq; rfl
        have heq1 : ReesEllipticPiece R d r n1 m1 = R := by unfold ReesEllipticPiece; rw [if_pos h1]
        rw [hcast R heq1 (0 : R), zero_mul]
      · rw [dif_pos h1, dif_neg h2]
    · rw [dif_neg h1]
  · intro m x
    change x = reesEllipticZero R d r 0 (m + 1)
    unfold reesEllipticZero
    have h0 : ellipticSupportBool d r 0 (m + 1) = false := by
      unfold ellipticSupportBool; simp only [↓reduceIte]; exact decide_eq_false (Nat.succ_ne_zero m)
    exact eq_of_eq_punit (by change ReesEllipticPiece R d r 0 (m + 1) = PUnit; unfold ReesEllipticPiece; rw [if_neg (by rw [h0]; exact Bool.false_ne_true)]) _ _

private def mkReesPiece {R : Type} [CommRing R] (d r n m : Nat)
    (h : ellipticSupportBool d r n m = true) (v : R) : ReesEllipticPiece R d r n m :=
  cast (by unfold ReesEllipticPiece; rw [if_pos h]) v

private theorem mkReesPiece_cast {R : Type} [CommRing R] (d r : Nat)
    {n1 m1 n2 m2 : Nat} (hn : n1 = n2) (hm : m1 = m2)
    (h1 : ellipticSupportBool d r n1 m1 = true)
    (h2 : ellipticSupportBool d r n2 m2 = true) (v : R) :
    (hn ▸ hm ▸ (mkReesPiece d r n1 m1 h1 v : (reesEllipticGrAlg R d r).Piece n1 m1)) =
    mkReesPiece d r n2 m2 h2 v := by
  cases hn; cases hm; rfl

private theorem mkReesPiece_mul {R : Type} [CommRing R] (d r n1 m1 n2 m2 : Nat)
    (h1 : ellipticSupportBool d r n1 m1 = true)
    (h2 : ellipticSupportBool d r n2 m2 = true)
    (h12 : ellipticSupportBool d r (n1 + n2) (m1 + m2) = true)
    (v1 v2 : R) :
    reesEllipticMul (mkReesPiece d r n1 m1 h1 v1) (mkReesPiece d r n2 m2 h2 v2) =
    mkReesPiece d r (n1 + n2) (m1 + m2) h12 (v1 * v2) := by
  unfold reesEllipticMul mkReesPiece
  simp only [h1, h2, h12, ↓reduceDIte]
  have hcast : ∀ (n m : Nat) (T : Type) (heq : ReesEllipticPiece R d r n m = T) (v : T),
      cast heq (cast heq.symm v) = v := by
    intro _ _ T heq v; cases heq; rfl
  have heq1 : ReesEllipticPiece R d r n1 m1 = R := by unfold ReesEllipticPiece; rw [if_pos h1]
  have heq2 : ReesEllipticPiece R d r n2 m2 = R := by unfold ReesEllipticPiece; rw [if_pos h2]
  rw [hcast n1 m1 R heq1 v1, hcast n2 m2 R heq2 v2]

private theorem mkReesPiece_ne_zero {R : Type} [CommRing R] (d r n m : Nat)
    (h : ellipticSupportBool d r n m = true) (v : R) (hv : v ≠ 0) :
    mkReesPiece d r n m h v ≠ reesEllipticZero R d r n m := by
  intro heq
  unfold mkReesPiece reesEllipticZero at heq
  simp only [h, ↓reduceDIte] at heq
  have hcast_inj : ∀ (T : Type) (he : ReesEllipticPiece R d r n m = T) (u w : T),
      cast he.symm u = cast he.symm w → u = w := by
    intro T he u w huw; cases he; exact huw
  exact hv (hcast_inj R (by unfold ReesEllipticPiece; rw [if_pos h]) v 0 heq)

private def reesTorsionGens (R : Type) [CommRing R] (d r : Nat) :
    List (Σ p : Nat × Nat, (reesEllipticGrAlg R d r).Piece p.1 p.2) :=
  (List.range (r + 1)).flatMap (fun k =>
    let ng := k + 1
    (List.range (d * ng + 1)).flatMap (fun mg =>
      if h : ellipticSupportBool d r ng mg = true then
        [⟨(ng, mg), mkReesPiece d r ng mg h (1 : R)⟩]
      else
        []))

private theorem reesTorsionGens_mem {R : Type} [CommRing R] (d r ng mg : Nat)
    (hng1 : 1 ≤ ng) (hng2 : ng ≤ r + 1) (hmg : mg ≤ d * ng)
    (hsupp : ellipticSupportBool d r ng mg = true) :
    (⟨(ng, mg), mkReesPiece d r ng mg hsupp (1 : R)⟩ :
      Σ p : Nat × Nat, (reesEllipticGrAlg R d r).Piece p.1 p.2) ∈ reesTorsionGens R d r := by
  unfold reesTorsionGens
  refine List.mem_flatMap.mpr ⟨ng - 1, List.mem_range.mpr (by omega), ?_⟩
  have hsub : ng - 1 + 1 = ng := by omega
  dsimp only
  rw [hsub]
  refine List.mem_flatMap.mpr ⟨mg, List.mem_range.mpr (Nat.lt_succ_of_le hmg), ?_⟩
  simp only [hsupp, ↓reduceDIte, List.mem_singleton]

private theorem ellipticSupportBool_le_dn (d r n m : Nat) (hn : 1 ≤ n)
    (h : ellipticSupportBool d r n m = true) : m ≤ d * n := by
  unfold ellipticSupportBool at h
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at h
  split at h
  · omega
  · split at h
    · omega
    · split at h
      · omega
      · cases h

private theorem reesElliptic_torsion_fingen (R : Type) [CommRing R] (d r : Nat)
    (h10 : (1 : R) ≠ 0) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    HasFinGenIrrelIdeal (reesEllipticGrAlg R d r) := by
  refine ⟨reesTorsionGens R d r, ?_, ?_⟩
  · intro entry hmem
    unfold reesTorsionGens at hmem
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hmem2⟩
    rcases List.mem_flatMap.mp hmem2 with ⟨mg, _, hmem3⟩
    split at hmem3
    · rename_i hsupp
      rcases List.mem_singleton.mp hmem3 with rfl
      exact ⟨Nat.succ_pos k, mkReesPiece_ne_zero d r (k + 1) mg hsupp 1 h10⟩
    · cases hmem3
  · intro n m hn x
    by_cases hsupp : ellipticSupportBool d r n m = true
    · have hx_repr : ∃ v : R, x = mkReesPiece d r n m hsupp v := by
        refine ⟨cast (by change ReesEllipticPiece R d r n m = R; unfold ReesEllipticPiece; rw [if_pos hsupp]) x, ?_⟩
        unfold mkReesPiece
        have hcast : ∀ (T : Type) (heq : ReesEllipticPiece R d r n m = T) (v : ReesEllipticPiece R d r n m),
            v = cast heq.symm (cast heq v) := by
          intro T heq v; cases heq; rfl
        exact hcast R (by unfold ReesEllipticPiece; rw [if_pos hsupp]) x
      rcases hx_repr with ⟨v, rfl⟩
      have hle_dn := ellipticSupportBool_le_dn d r n m hn hsupp
      by_cases hn_small : n ≤ r + 1
      · -- Factor as (0, 0) * (n, m)
        have h00 : ellipticSupportBool d r 0 0 = true := by
          unfold ellipticSupportBool; simp only [↓reduceIte, decide_true]
        have hmem := reesTorsionGens_mem (R := R) d r n m hn hn_small hle_dn hsupp
        have hmul_in := inHomogIdeal_mem_mul (reesEllipticGrAlg R d r) (reesElliptic_valid R d r)
          (reesTorsionGens R d r) ⟨(n, m), mkReesPiece d r n m hsupp 1⟩ hmem
          0 0 n m (Nat.zero_add n) (Nat.zero_add m) (mkReesPiece (R := R) d r 0 0 h00 v)
        have h12 : ellipticSupportBool d r (0 + n) (0 + m) = true := by
          simp only [Nat.zero_add]; exact hsupp
        have hmul_eq : (reesEllipticGrAlg R d r).mul (n1 := 0) (m1 := 0) (n2 := n) (m2 := m)
            (mkReesPiece (R := R) d r 0 0 h00 v) (mkReesPiece (R := R) d r n m hsupp 1) =
            mkReesPiece (R := R) d r (0 + n) (0 + m) h12 (v * 1) :=
          mkReesPiece_mul d r 0 0 n m h00 hsupp h12 v 1
        rw [hmul_eq, mul_one] at hmul_in
        have hcast_eq := mkReesPiece_cast (R := R) d r (Nat.zero_add n) (Nat.zero_add m) h12 hsupp v
        exact hcast_eq ▸ hmul_in
      · by_cases hm_big : d * r ≤ m
        · -- Factor as (n - r, m - d * r) * (r, d * r)
          have hr_supp : ellipticSupportBool d r r (d * r) = true := by
            unfold ellipticSupportBool
            have hr0 : r ≠ 0 := by omega
            have h1 : ¬ (d * r + 2 ≤ d * r) := by omega
            have h2 : ¬ (d * r + 1 = d * r) := by omega
            simp only [hr0, h1, h2, ↓reduceIte, decide_eq_true_eq]
            exact ⟨hr, Nat.dvd_refl r⟩
          have hmem := reesTorsionGens_mem (R := R) d r r (d * r) hr (by omega) (Nat.le_refl _) hr_supp
          let n' := n - r
          let m' := m - d * r
          have hn' : n' + r = n := by dsimp only [n']; omega
          have hm' : m' + d * r = m := by dsimp only [m']; omega
          have hdn_split : d * n = d * n' + d * r := by
            conv => lhs; rw [← hn', Nat.mul_add]
          have hn'_supp : ellipticSupportBool d r n' m' = true := by
            unfold ellipticSupportBool at hsupp ⊢
            have hn0 : n ≠ 0 := by omega
            have hn'0 : n' ≠ 0 := by dsimp only [n']; omega
            simp only [hn0, ↓reduceIte] at hsupp
            simp only [hn'0, ↓reduceIte]
            by_cases hlt2 : m + 2 ≤ d * n
            · have hlt2' : m' + 2 ≤ d * n' := by omega
              simp only [hlt2', ↓reduceIte]
            · simp only [hlt2, ↓reduceIte] at hsupp
              by_cases heq1 : m + 1 = d * n
              · simp only [heq1, ↓reduceIte, decide_eq_true_eq] at hsupp
                have h1' : ¬ (m' + 2 ≤ d * n') := by omega
                have h2' : m' + 1 = d * n' := by omega
                simp only [h1', h2', ↓reduceIte, decide_eq_true_eq]
                rcases hsupp with rfl | hndvd
                · omega
                · right
                  intro hdvd'
                  exact hndvd (by rw [← hn']; exact Nat.dvd_add hdvd' (Nat.dvd_refl r))
              · simp only [heq1, ↓reduceIte] at hsupp
                have heq0 : m = d * n := by omega
                simp only [heq0, ↓reduceIte, decide_eq_true_eq] at hsupp
                have h1' : ¬ (m' + 2 ≤ d * n') := by omega
                have h2' : ¬ (m' + 1 = d * n') := by omega
                have h3' : m' = d * n' := by omega
                rw [if_neg h1', if_neg h2', if_pos h3', decide_eq_true_eq]
                refine ⟨hr, ?_⟩
                have hdvd_sum : r ∣ n' + r := by rw [hn']; exact hsupp.2
                exact (Nat.dvd_add_left (Nat.dvd_refl r)).mp hdvd_sum
          have hmul_in := inHomogIdeal_mem_mul (reesEllipticGrAlg R d r) (reesElliptic_valid R d r)
            (reesTorsionGens R d r) ⟨(r, d * r), mkReesPiece d r r (d * r) hr_supp 1⟩ hmem
            n' m' n m hn' hm' (mkReesPiece d r n' m' hn'_supp v)
          have h12 : ellipticSupportBool d r (n' + r) (m' + d * r) = true := by
            rw [hn', hm']; exact hsupp
          have hmul_eq : (reesEllipticGrAlg R d r).mul
              (mkReesPiece d r n' m' hn'_supp v) (mkReesPiece d r r (d * r) hr_supp 1) =
              mkReesPiece d r (n' + r) (m' + d * r) h12 (v * 1) :=
            mkReesPiece_mul d r n' m' r (d * r) hn'_supp hr_supp h12 v 1
          rw [hmul_eq, mul_one] at hmul_in
          have hcast_eq := mkReesPiece_cast (R := R) d r hn' hm' h12 hsupp v
          exact hcast_eq ▸ hmul_in
        · -- Factor as (n - 1, m) * (1, 0)
          have h10_supp : ellipticSupportBool d r 1 0 = true := by
            unfold ellipticSupportBool
            have h2le : 0 + 2 ≤ d * 1 := by rw [Nat.mul_one]; omega
            simp only [Nat.one_ne_zero, h2le, ↓reduceIte]
          have hmem := reesTorsionGens_mem (R := R) d r 1 0 (Nat.le_refl 1) (by omega)
            (Nat.zero_le _) h10_supp
          let n' := n - 1
          have hn' : n' + 1 = n := by dsimp only [n']; omega
          have hm' : m + 0 = m := Nat.add_zero m
          have hn'_supp : ellipticSupportBool d r n' m = true := by
            unfold ellipticSupportBool
            have hn'0 : n' ≠ 0 := by dsimp only [n']; omega
            have hge : r + 1 ≤ n' := by dsimp only [n']; omega
            have hdn' : d * r + d ≤ d * n' := by
              calc d * r + d = d * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ ≤ d * n' := Nat.mul_le_mul_left d hge
            have hlt2' : m + 2 ≤ d * n' := by omega
            simp only [hn'0, hlt2', ↓reduceIte]
          have hmul_in := inHomogIdeal_mem_mul (reesEllipticGrAlg R d r) (reesElliptic_valid R d r)
            (reesTorsionGens R d r) ⟨(1, 0), mkReesPiece d r 1 0 h10_supp 1⟩ hmem
            n' m n m hn' hm' (mkReesPiece d r n' m hn'_supp v)
          have h12 : ellipticSupportBool d r (n' + 1) (m + 0) = true := by
            rw [hn', hm']; exact hsupp
          have hmul_eq : (reesEllipticGrAlg R d r).mul
              (mkReesPiece d r n' m hn'_supp v) (mkReesPiece d r 1 0 h10_supp 1) =
              mkReesPiece d r (n' + 1) (m + 0) h12 (v * 1) :=
            mkReesPiece_mul d r n' m 1 0 hn'_supp h10_supp h12 v 1
          rw [hmul_eq, mul_one] at hmul_in
          have hcast_eq := mkReesPiece_cast (R := R) d r hn' hm' h12 hsupp v
          exact hcast_eq ▸ hmul_in
    · have hx_zero : x = reesEllipticZero R d r n m :=
        eq_of_eq_punit (by change ReesEllipticPiece R d r n m = PUnit; unfold ReesEllipticPiece; rw [if_neg hsupp]) _ _
      rw [hx_zero]
      exact inHomogIdeal_zero (reesEllipticGrAlg R d r) (reesTorsionGens R d r) n m

private theorem reesElliptic_nontorsion_not_fingen (R : Type) [CommRing R] (d : Nat)
    (h10 : (1 : R) ≠ 0) (hd : 3 ≤ d) :
    ¬ HasFinGenIrrelIdeal (reesEllipticGrAlg R d 0) := by
  apply part1_strict_slope (reesEllipticGrAlg R d 0) d (reesElliptic_valid R d 0) (by omega)
  · intro n m hn hge hnz
    rcases hnz with ⟨x, hx⟩
    apply hx
    have hsupp : ellipticSupportBool d 0 n m = false := by
      unfold ellipticSupportBool
      have hn0 : n ≠ 0 := by omega
      have h1 : ¬ (m + 2 ≤ d * n) := by omega
      have h2 : ¬ (m + 1 = d * n) := by omega
      simp only [hn0, h1, h2, ↓reduceIte]
      split
      · exact decide_eq_false (by omega)
      · rfl
    exact eq_of_eq_punit (by change ReesEllipticPiece R d 0 n m = _; unfold ReesEllipticPiece; rw [if_neg (by rw [hsupp]; exact Bool.false_ne_true)]) _ _
  · intro n hn
    have hsupp : ellipticSupportBool d 0 n (d * n - 1) = true := by
      unfold ellipticSupportBool
      have hn0 : n ≠ 0 := by omega
      have hdn : 1 ≤ d * n := Nat.mul_le_mul (by omega : 1 ≤ d) hn
      have h1 : ¬ (d * n - 1 + 2 ≤ d * n) := by omega
      have h2 : d * n - 1 + 1 = d * n := by omega
      simp only [hn0, h1, h2, ↓reduceIte, true_or, decide_true]
    exact ⟨mkReesPiece d 0 n (d * n - 1) hsupp 1,
      mkReesPiece_ne_zero d 0 n (d * n - 1) hsupp 1 h10⟩

end OMA.P_mo_131639

open OMA.P_mo_131639 in
theorem OMA.solution : type_of% @OMA.S_mo_131639.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ G hG hfg hne
    exact part1_slope_attainment G hG hfg hne
  · intro R _ G d hG hd hup hlo
    exact part1_strict_slope G d hG hd hup hlo
  · intro R _ d h10 _
    exact part2_veronese R d h10
  · intro d r n m
    exact part3_dim_equiv d r n m
  · intro R _ d r h10 hd hr
    exact ⟨reesElliptic_valid R d r, reesElliptic_torsion_fingen R d r h10 hd hr⟩
  · intro R _ d h10 hd
    exact ⟨reesElliptic_valid R d 0, reesElliptic_nontorsion_not_fingen R d h10 hd⟩
