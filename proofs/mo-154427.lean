import OMAStatements.S_mo_154427

-- Problem: metric entropy for Lipschitz functions
-- Upstream: formal-conjectures statements/mo-154427.lean:0 (declaration OMA.S_mo_154427.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_154427

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private lemma mesh_zero : mesh 0 = 1 := by
  simp [mesh]

private lemma mesh_succ (n : ℕ) : mesh (n + 1) = mesh n / 2 := by
  unfold mesh
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [div_eq_mul_inv]

private lemma lip_abs_sub_le {X : Type} [MetricSpace X] (f : Lip X) (x y : X) :
    |f.1 x - f.1 y| ≤ dist x y := by
  have h := (lipschitzWith_iff_dist_le_mul.mp f.2.1) x y
  simpa [Real.dist_eq] using h

private lemma part1 {X : Type} [MetricSpace X]
    (n : ℕ) (s : ℕ → Finset X) (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) :
    FunCover (X := X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n + 1), (s i).card)) := by
  classical
  let q : ℕ → Lip X → X → ℤ := fun i f x => ⌊f.1 x / mesh i⌋
  have hq_le : ∀ i f x, (q i f x : ℝ) * mesh i ≤ f.1 x := by
    intro i f x
    exact (le_div_iff₀ (mesh_pos i)).mp (Int.floor_le (f.1 x / mesh i))
  have hq_lt : ∀ i f x, f.1 x < ((q i f x : ℝ) + 1) * mesh i := by
    intro i f x
    exact (div_lt_iff₀ (mesh_pos i)).mp (Int.lt_floor_add_one (f.1 x / mesh i))
  let parent : (k : ℕ) → k ≤ n → X → X := fun k hk x => (hs k hk x).choose
  have hparent_mem : ∀ k hk x, parent k hk x ∈ s k :=
    fun k hk x => (hs k hk x).choose_spec.1
  have hparent_dist : ∀ k hk x, dist x (parent k hk x) ≤ mesh k :=
    fun k hk x => (hs k hk x).choose_spec.2
  let dcode : (i : Fin (n + 1)) → Lip X → {y // y ∈ s i.1} → ℤ := fun i f x =>
    match hi : i.1 with
    | 0 => q 0 f x.1 + 1
    | k + 1 => q (k + 1) f x.1 - 2 * q k f (parent k (by omega) x.1) + 2
  have hdcode_bounds : ∀ i f x, 0 ≤ dcode i f x ∧ dcode i f x < 8 := by
    intro i f x
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      dsimp only [dcode]
      have hrange := f.2.2 x.1
      have hlo : (-1 : ℝ) ≤ f.1 x.1 := hrange.1
      have hhi : f.1 x.1 ≤ 1 := hrange.2
      have hm0 : mesh 0 = 1 := mesh_zero
      have h1 : ((-1 : ℤ) : ℝ) < ((q 0 f x.1 + 1 : ℤ) : ℝ) := by
        have := hq_lt 0 f x.1
        rw [hm0, mul_one] at this
        push_cast
        linarith
      have h2 : ((q 0 f x.1 : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
        have := hq_le 0 f x.1
        rw [hm0, mul_one] at this
        push_cast
        linarith
      have h1' : (-1 : ℤ) < q 0 f x.1 + 1 := Int.cast_lt.mp h1
      have h2' : q 0 f x.1 < 2 := Int.cast_lt.mp h2
      omega
    | succ k =>
      dsimp only [dcode]
      have hk : k ≤ n := by omega
      let p : X := parent k hk x.1
      have hmpos : 0 < mesh (k + 1) := mesh_pos (k + 1)
      have hmk : mesh k = 2 * mesh (k + 1) := by rw [mesh_succ]; ring
      have hlip : |f.1 x.1 - f.1 p| ≤ 2 * mesh (k + 1) := by
        have h1 := lip_abs_sub_le f x.1 p
        have h2 := hparent_dist k hk x.1
        linarith
      have hlip_lo : f.1 p - 2 * mesh (k + 1) ≤ f.1 x.1 := by
        have := (abs_le.mp hlip).1; linarith
      have hlip_hi : f.1 x.1 ≤ f.1 p + 2 * mesh (k + 1) := by
        have := (abs_le.mp hlip).2; linarith
      have hp_lo : (q k f p : ℝ) * (2 * mesh (k + 1)) ≤ f.1 p := by
        rw [← hmk]; exact hq_le k f p
      have hp_hi : f.1 p < ((q k f p : ℝ) + 1) * (2 * mesh (k + 1)) := by
        rw [← hmk]; exact hq_lt k f p
      have hx_lo := hq_le (k + 1) f x.1
      have hx_hi := hq_lt (k + 1) f x.1
      have hlo_mul : ((2 * q k f p - 2 : ℤ) : ℝ) * mesh (k + 1) <
          ((q (k + 1) f x.1 + 1 : ℤ) : ℝ) * mesh (k + 1) := by
        push_cast
        linarith
      have hhi_mul : ((q (k + 1) f x.1 : ℤ) : ℝ) * mesh (k + 1) <
          ((2 * q k f p + 4 : ℤ) : ℝ) * mesh (k + 1) := by
        push_cast
        linarith
      have hlo_z : 2 * q k f p - 2 < q (k + 1) f x.1 + 1 :=
        Int.cast_lt.mp (lt_of_mul_lt_mul_right hlo_mul (le_of_lt hmpos))
      have hhi_z : q (k + 1) f x.1 < 2 * q k f p + 4 :=
        Int.cast_lt.mp (lt_of_mul_lt_mul_right hhi_mul (le_of_lt hmpos))
      dsimp only [p] at hlo_z hhi_z
      omega
  let Code := (i : Fin (n + 1)) → {y // y ∈ s i.1} → Fin 8
  let code : Lip X → Code := fun f i x =>
    ⟨(dcode i f x).toNat, by have := hdcode_bounds i f x; omega⟩
  have hcode_eq_q : ∀ f g, code f = code g → ∀ i (hi : i ≤ n), ∀ x ∈ s i, q i f x = q i g x := by
    intro f g hfg i
    induction i with
    | zero =>
      intro hi x hx
      have h0 : code f ⟨0, Nat.zero_lt_succ n⟩ ⟨x, hx⟩ = code g ⟨0, Nat.zero_lt_succ n⟩ ⟨x, hx⟩ := by
        rw [hfg]
      have hval : (dcode ⟨0, Nat.zero_lt_succ n⟩ f ⟨x, hx⟩).toNat =
          (dcode ⟨0, Nat.zero_lt_succ n⟩ g ⟨x, hx⟩).toNat := congrArg Fin.val h0
      have hb1 := hdcode_bounds ⟨0, Nat.zero_lt_succ n⟩ f ⟨x, hx⟩
      have hb2 := hdcode_bounds ⟨0, Nat.zero_lt_succ n⟩ g ⟨x, hx⟩
      dsimp only [dcode] at hval hb1 hb2
      omega
    | succ k ih =>
      intro hi x hx
      have h1 : code f ⟨k + 1, by omega⟩ ⟨x, hx⟩ = code g ⟨k + 1, by omega⟩ ⟨x, hx⟩ := by
        rw [hfg]
      have hval : (dcode ⟨k + 1, by omega⟩ f ⟨x, hx⟩).toNat =
          (dcode ⟨k + 1, by omega⟩ g ⟨x, hx⟩).toNat := congrArg Fin.val h1
      have hb1 := hdcode_bounds ⟨k + 1, by omega⟩ f ⟨x, hx⟩
      have hb2 := hdcode_bounds ⟨k + 1, by omega⟩ g ⟨x, hx⟩
      dsimp only [dcode] at hval hb1 hb2
      have hpar : q k f (parent k (by omega) x) = q k g (parent k (by omega) x) :=
        ih (by omega) (parent k (by omega) x) (hparent_mem k (by omega) x)
      omega
  have hcode_close : ∀ f g, code f = code g → ∀ x, |f.1 x - g.1 x| ≤ 3 * mesh n := by
    intro f g hfg x
    obtain ⟨y, hys, hxy⟩ := hs n le_rfl x
    have hqy : q n f y = q n g y := hcode_eq_q f g hfg n le_rfl y hys
    have hf_lo := hq_le n f y
    have hf_hi := hq_lt n f y
    have hg_lo := hq_le n g y
    have hg_hi := hq_lt n g y
    rw [hqy] at hf_lo hf_hi
    have hfx := abs_le.mp (lip_abs_sub_le f x y)
    have hgx := abs_le.mp (lip_abs_sub_le g x y)
    rw [abs_le]
    constructor <;> linarith
  have hcard_code : Fintype.card Code = 8 ^ (∑ i ∈ Finset.range (n + 1), (s i).card) := by
    simp only [Code, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => (s i).card)]
  let hit : Finset Code := Finset.univ.filter (fun c => ∃ f : Lip X, code f = c)
  let S : Finset (Lip X) := hit.attach.image (fun c => (Finset.mem_filter.mp c.2).2.choose)
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ hit.attach.card := Finset.card_image_le
      _ = hit.card := Finset.card_attach
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card Code := Finset.card_univ
      _ = 8 ^ (∑ i ∈ Finset.range (n + 1), (s i).card) := hcard_code
  · intro f
    have hmem : code f ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f, rfl⟩⟩
    let c : {c // c ∈ hit} := ⟨code f, hmem⟩
    let g : Lip X := (Finset.mem_filter.mp c.2).2.choose
    have hg_mem : g ∈ S := Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩
    have hcg : code g = code f := (Finset.mem_filter.mp c.2).2.choose_spec
    exact ⟨g, hg_mem, hcode_close f g hcg.symm⟩

private lemma sum_pow_le_two_mul_pow {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), K ^ i ≤ 2 * K ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 * K ^ m ≤ K * K ^ m := Nat.mul_le_mul_right (K ^ m) hK
    have h2 : K ^ (m + 1) = K * K ^ m := by rw [pow_succ']
    omega

private lemma part2 {X : Type} [MetricSpace X] [Nonempty X]
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (K : ℕ) (hK : 2 ≤ K)
    (hdoub : ∀ (x : X) (r : ℝ), 0 < r → ∃ s : Finset X, s.card ≤ K ∧
      ∀ y : X, dist y x ≤ r → ∃ z ∈ s, dist y z ≤ r / 2)
    (n : ℕ) :
    FunCover (X := X) (3 * mesh n) (8 ^ (2 * K ^ n)) := by
  classical
  let sPair : (i : ℕ) → { A : Finset X // BaseCover (mesh i) A ∧ A.card ≤ K ^ i } :=
    Nat.rec
      ⟨{Classical.arbitrary X}, by
        refine ⟨?_, by simp⟩
        intro x
        refine ⟨Classical.arbitrary X, Finset.mem_singleton_self _, ?_⟩
        rw [mesh_zero]
        exact hdiam x _⟩
      (fun i prev =>
        let step : X → Finset X := fun x => (hdoub x (mesh i) (mesh_pos i)).choose
        ⟨prev.1.biUnion step, by
          refine ⟨?_, ?_⟩
          · intro y
            obtain ⟨x, hx, hxy⟩ := prev.2.1 y
            have hspec := (hdoub x (mesh i) (mesh_pos i)).choose_spec.2
            obtain ⟨z, hz, hyz⟩ := hspec y hxy
            refine ⟨z, Finset.mem_biUnion.mpr ⟨x, hx, hz⟩, ?_⟩
            rw [mesh_succ]
            exact hyz
          · calc
              (prev.1.biUnion step).card ≤ ∑ x ∈ prev.1, (step x).card := Finset.card_biUnion_le
              _ ≤ ∑ _x ∈ prev.1, K :=
                Finset.sum_le_sum (fun x _ => (hdoub x (mesh i) (mesh_pos i)).choose_spec.1)
              _ = prev.1.card * K := by simp
              _ ≤ K ^ i * K := Nat.mul_le_mul_right K prev.2.2
              _ = K ^ (i + 1) := by rw [pow_succ]⟩)
  let s : ℕ → Finset X := fun i => (sPair i).1
  obtain ⟨S, hScard, hScov⟩ := part1 n s (fun i _ => (sPair i).2.1)
  refine ⟨S, ?_, hScov⟩
  have hsum : ∑ i ∈ Finset.range (n + 1), (s i).card ≤ 2 * K ^ n := by
    calc
      ∑ i ∈ Finset.range (n + 1), (s i).card ≤ ∑ i ∈ Finset.range (n + 1), K ^ i :=
        Finset.sum_le_sum (fun i _ => (sPair i).2.2)
      _ ≤ 2 * K ^ n := sum_pow_le_two_mul_pow hK n
  exact hScard.trans (Nat.pow_le_pow_right (by norm_num) hsum)

private lemma part3 {X : Type} [MetricSpace X]
    (r : ℝ) (t : Finset X) (hr : 0 < r) (h3r : 3 * r ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3 * r ≤ dist x y) :
    ¬ ∃ M : ℕ, M < 2 ^ t.card ∧ FunCover (X := X) r M := by
  classical
  rintro ⟨M, hM, S, hScard, hScov⟩
  let sign : ({y // y ∈ t} → Bool) → {y // y ∈ t} → ℝ := fun σ y => if σ y then 1 else -1
  let fval : ({y // y ∈ t} → Bool) → X → ℝ := fun σ x =>
    ∑ y ∈ t.attach, sign σ y * max (3 * r / 2 - dist x y.1) 0
  have hsign_abs : ∀ σ y, |sign σ y| = 1 := by
    intro σ y
    dsimp only [sign]
    cases σ y <;> norm_num
  have hval_zero : ∀ σ x, (∀ y : {z // z ∈ t}, 3 * r / 2 ≤ dist x y.1) → fval σ x = 0 := by
    intro σ x hall
    refine Finset.sum_eq_zero ?_
    intro y _
    have hle : 3 * r / 2 - dist x y.1 ≤ 0 := by linarith [hall y]
    rw [max_eq_right hle, mul_zero]
  have hval_active : ∀ σ x (y : {z // z ∈ t}), dist x y.1 < 3 * r / 2 →
      fval σ x = sign σ y * (3 * r / 2 - dist x y.1) := by
    intro σ x y hxy
    dsimp only [fval]
    rw [Finset.sum_eq_single y]
    · rw [max_eq_left (by linarith)]
    · intro y' _ hne
      have hne' : y.1 ≠ y'.1 := fun h => hne (Subtype.ext h).symm
      have hd : 3 * r ≤ dist y.1 y'.1 := hsep y.1 y.2 y'.1 y'.2 hne'
      have htri : dist y.1 y'.1 ≤ dist y.1 x + dist x y'.1 := dist_triangle y.1 x y'.1
      rw [dist_comm y.1 x] at htri
      have hle : 3 * r / 2 - dist x y'.1 ≤ 0 := by linarith
      rw [max_eq_right hle, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_attach _ y))
  have hrange : ∀ σ x, fval σ x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro σ x
    by_cases h : ∃ y : {z // z ∈ t}, dist x y.1 < 3 * r / 2
    · obtain ⟨y, hy⟩ := h
      rw [hval_active σ x y hy]
      have hnonneg : 0 ≤ dist x y.1 := dist_nonneg
      have habs : |sign σ y * (3 * r / 2 - dist x y.1)| ≤ 1 := by
        rw [abs_mul, hsign_abs, one_mul, abs_of_pos (by linarith)]
        linarith
      exact abs_le.mp habs
    · have hall : ∀ y : {z // z ∈ t}, 3 * r / 2 ≤ dist x y.1 := by
        intro y
        exact le_of_not_gt (fun hy => h ⟨y, hy⟩)
      rw [hval_zero σ x hall]
      exact ⟨by norm_num, by norm_num⟩
  have hlip : ∀ σ, LipschitzWith 1 (fval σ) := by
    intro σ
    rw [lipschitzWith_iff_dist_le_mul]
    intro x1 x2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    by_cases h1 : ∃ y1 : {z // z ∈ t}, dist x1 y1.1 < 3 * r / 2
    · obtain ⟨y1, hy1⟩ := h1
      have hv1 := hval_active σ x1 y1 hy1
      by_cases h2 : ∃ y2 : {z // z ∈ t}, dist x2 y2.1 < 3 * r / 2
      · obtain ⟨y2, hy2⟩ := h2
        have hv2 := hval_active σ x2 y2 hy2
        rw [hv1, hv2]
        by_cases heq : y1 = y2
        · subst heq
          have htri1 : dist x1 y1.1 ≤ dist x1 x2 + dist x2 y1.1 := dist_triangle x1 x2 y1.1
          have htri2 : dist x2 y1.1 ≤ dist x2 x1 + dist x1 y1.1 := dist_triangle x2 x1 y1.1
          rw [dist_comm x2 x1] at htri2
          have hsub : sign σ y1 * (3 * r / 2 - dist x1 y1.1) -
              sign σ y1 * (3 * r / 2 - dist x2 y1.1) =
              sign σ y1 * (dist x2 y1.1 - dist x1 y1.1) := by ring
          rw [hsub, abs_mul, hsign_abs, one_mul, abs_le]
          constructor <;> linarith
        · have hne : y1.1 ≠ y2.1 := fun h => heq (Subtype.ext h)
          have hd : 3 * r ≤ dist y1.1 y2.1 := hsep y1.1 y1.2 y2.1 y2.2 hne
          have htri1 : dist y1.1 y2.1 ≤ dist y1.1 x1 + dist x1 y2.1 := dist_triangle y1.1 x1 y2.1
          have htri2 : dist x1 y2.1 ≤ dist x1 x2 + dist x2 y2.1 := dist_triangle x1 x2 y2.1
          rw [dist_comm y1.1 x1] at htri1
          have ha1 : |sign σ y1 * (3 * r / 2 - dist x1 y1.1)| = 3 * r / 2 - dist x1 y1.1 := by
            rw [abs_mul, hsign_abs, one_mul, abs_of_pos (by linarith)]
          have ha2 : |sign σ y2 * (3 * r / 2 - dist x2 y2.1)| = 3 * r / 2 - dist x2 y2.1 := by
            rw [abs_mul, hsign_abs, one_mul, abs_of_pos (by linarith)]
          have hsum := abs_sub (sign σ y1 * (3 * r / 2 - dist x1 y1.1))
            (sign σ y2 * (3 * r / 2 - dist x2 y2.1))
          linarith
      · have hall2 : ∀ y : {z // z ∈ t}, 3 * r / 2 ≤ dist x2 y.1 :=
          fun y => le_of_not_gt (fun hy => h2 ⟨y, hy⟩)
        rw [hv1, hval_zero σ x2 hall2, sub_zero, abs_mul, hsign_abs, one_mul,
          abs_of_pos (by linarith)]
        have htri : dist x2 y1.1 ≤ dist x2 x1 + dist x1 y1.1 := dist_triangle x2 x1 y1.1
        rw [dist_comm x2 x1] at htri
        linarith [hall2 y1]
    · have hall1 : ∀ y : {z // z ∈ t}, 3 * r / 2 ≤ dist x1 y.1 :=
        fun y => le_of_not_gt (fun hy => h1 ⟨y, hy⟩)
      by_cases h2 : ∃ y2 : {z // z ∈ t}, dist x2 y2.1 < 3 * r / 2
      · obtain ⟨y2, hy2⟩ := h2
        rw [hval_zero σ x1 hall1, hval_active σ x2 y2 hy2, zero_sub, abs_neg,
          abs_mul, hsign_abs, one_mul, abs_of_pos (by linarith)]
        have htri : dist x1 y2.1 ≤ dist x1 x2 + dist x2 y2.1 := dist_triangle x1 x2 y2.1
        linarith [hall1 y2]
      · have hall2 : ∀ y : {z // z ∈ t}, 3 * r / 2 ≤ dist x2 y.1 :=
          fun y => le_of_not_gt (fun hy => h2 ⟨y, hy⟩)
        rw [hval_zero σ x1 hall1, hval_zero σ x2 hall2, sub_self, abs_zero]
        exact dist_nonneg
  let F : ({y // y ∈ t} → Bool) → Lip X := fun σ => ⟨fval σ, hlip σ, hrange σ⟩
  let φ : ({y // y ∈ t} → Bool) → {g // g ∈ S} := fun σ =>
    ⟨(hScov (F σ)).choose, (hScov (F σ)).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := by
    intro σ1 σ2 heq
    by_contra hne
    have hex : ∃ y : {z // z ∈ t}, σ1 y ≠ σ2 y := by
      by_contra hall
      apply hne
      funext y
      by_contra hy
      exact hall ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hex
    have h1 := (hScov (F σ1)).choose_spec.2 y.1
    have h2 := (hScov (F σ2)).choose_spec.2 y.1
    have hg : (hScov (F σ1)).choose = (hScov (F σ2)).choose := congrArg Subtype.val heq
    rw [hg] at h1
    have hv1 : fval σ1 y.1 = sign σ1 y * (3 * r / 2) := by
      have := hval_active σ1 y.1 y (by rw [dist_self]; linarith)
      simpa [dist_self] using this
    have hv2 : fval σ2 y.1 = sign σ2 y * (3 * r / 2) := by
      have := hval_active σ2 y.1 y (by rw [dist_self]; linarith)
      simpa [dist_self] using this
    have hdiff : |fval σ1 y.1 - fval σ2 y.1| = 3 * r := by
      rw [hv1, hv2]
      dsimp only [sign]
      cases hσ1 : σ1 y <;> cases hσ2 : σ2 y
      · exact False.elim (hy (by rw [hσ1, hσ2]))
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        have hring : (-1 : ℝ) * (3 * r / 2) - 1 * (3 * r / 2) = -(3 * r) := by ring
        rw [hring, abs_neg, abs_of_pos (by linarith)]
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        have hring : (1 : ℝ) * (3 * r / 2) - (-1) * (3 * r / 2) = 3 * r := by ring
        rw [hring, abs_of_pos (by linarith)]
      · exact False.elim (hy (by rw [hσ1, hσ2]))
    have hle1 := abs_le.mp h1
    have hle2 := abs_le.mp h2
    have hle_diff : |fval σ1 y.1 - fval σ2 y.1| ≤ 2 * r := by
      rw [abs_le]
      change -(2 * r) ≤ (F σ1).1 y.1 - (F σ2).1 y.1 ∧ (F σ1).1 y.1 - (F σ2).1 y.1 ≤ 2 * r
      constructor <;> linarith
    linarith
  have hcard_le : 2 ^ t.card ≤ M := by
    have hle := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
    exact hle.trans hScard
  omega

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  intro X _ _ hdiam
  exact ⟨part1, part2 hdiam, part3⟩
