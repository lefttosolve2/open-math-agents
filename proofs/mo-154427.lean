import OMAStatements.S_mo_154427
import Mathlib

open OMA.S_mo_154427

namespace OMAaux

lemma mesh_eq (n : ℕ) : mesh n = ((2:ℝ)^n)⁻¹ := by
  unfold mesh
  rw [zpow_neg, zpow_natCast]

lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  rw [mesh_eq]; positivity

lemma mesh_mul (n : ℕ) : mesh n * 2^n = 1 := by
  rw [mesh_eq]
  have : (0:ℝ) < 2^n := by positivity
  field_simp

lemma mesh_succ (n : ℕ) : mesh n = 2 * mesh (n+1) := by
  rw [mesh_eq, mesh_eq, pow_succ]
  field_simp

/-- Part 3: the lower bound. -/
lemma part3 (X : Type) [MetricSpace X] (r : ℝ) (t : Finset X) (hr : 0 < r) (hr1 : 3*r ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3*r ≤ dist x y) :
    ¬ ∃ M : ℕ, M < 2 ^ t.card ∧ FunCover (X:=X) r M := by
  classical
  rintro ⟨M, hM, S, hSM, hS⟩
  have hG : ∀ ε : Finset X, ∃ g : Lip X,
      ∀ y ∈ t, g.1 y = if y ∈ ε then 3*r/2 else -(3*r/2) := by
    intro ε
    have hL : LipschitzOnWith 1 (fun y : X => if y ∈ ε then 3*r/2 else -(3*r/2))
        (↑t : Set X) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simp only [NNReal.coe_one, one_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have h3 := hsep x hx y hy hxy
        rw [Real.dist_eq]
        by_cases h1 : x ∈ ε <;> by_cases h2 : y ∈ ε <;>
          simp only [h1, h2, if_true, if_false] <;>
          rw [abs_le] <;> constructor <;> linarith
    obtain ⟨g, hg, hfg⟩ := hL.extend_real
    refine ⟨⟨fun x => max (-1) (min 1 (g x)), ?_, ?_⟩, ?_⟩
    · exact LipschitzWith.const_max (LipschitzWith.const_min hg 1) (-1)
    · intro x
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)
    · intro y hy
      have h4 := hfg hy
      simp only at h4
      show max (-1) (min 1 (g y)) = _
      rw [← h4]
      by_cases h1 : y ∈ ε
      · simp only [h1, if_true]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      · simp only [h1, if_false]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  choose G hG using hG
  choose φ hφS hφ using fun ε : Finset X => hS (G ε)
  have hcard : S.card < t.powerset.card := by
    rw [Finset.card_powerset]; omega
  obtain ⟨ε, hε, ε', hε', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := φ) (fun a _ => hφS a)
  have hex : ∃ y ∈ t, ¬ (y ∈ ε ↔ y ∈ ε') := by
    by_contra hcon
    apply hne
    ext y
    by_cases hyt : y ∈ t
    · by_contra hc
      exact hcon ⟨y, hyt, hc⟩
    · constructor
      · intro hy; exact absurd (Finset.mem_powerset.mp hε hy) hyt
      · intro hy; exact absurd (Finset.mem_powerset.mp hε' hy) hyt
  obtain ⟨y, hyt, hy⟩ := hex
  have h1 := hφ ε y
  have h2 := hφ ε' y
  rw [heq] at h1
  rw [hG ε y hyt] at h1
  rw [hG ε' y hyt] at h2
  rw [abs_le] at h1 h2
  by_cases ha : y ∈ ε <;> by_cases hb : y ∈ ε' <;>
    simp only [ha, hb, if_true, if_false] at h1 h2
  · exact hy (iff_of_true ha hb)
  · linarith [h1.1, h1.2, h2.1, h2.2]
  · linarith [h1.1, h1.2, h2.1, h2.2]
  · exact hy (iff_of_false ha hb)

lemma floor_eq_of_zmod (a b : ℝ) (hab : |a - b| < 7)
    (h : ((⌊a⌋ : ℤ) : ZMod 8) = ((⌊b⌋ : ℤ) : ZMod 8)) : ⌊a⌋ = ⌊b⌋ := by
  have hd : ((8:ℕ) : ℤ) ∣ ⌊b⌋ - ⌊a⌋ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  rw [abs_lt] at hab
  have h5 : |⌊b⌋ - ⌊a⌋| < ((8:ℕ) : ℤ) := by
    rw [abs_lt]
    constructor
    · have : ((-(8:ℤ) : ℤ) : ℝ) < ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) < ((8:ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd h5
  omega

lemma floors_eq (X : Type) [MetricSpace X] (n : ℕ) (s : ℕ → Finset X)
    (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) (f g : Lip X)
    (hcode : ∀ i ≤ n, ∀ y ∈ s i,
      ((⌊f.1 y * 2^i⌋ : ℤ) : ZMod 8) = ((⌊g.1 y * 2^i⌋ : ℤ) : ZMod 8)) :
    ∀ i ≤ n, ∀ y ∈ s i, ⌊f.1 y * 2^i⌋ = ⌊g.1 y * 2^i⌋ := by
  intro i
  induction i with
  | zero =>
    intro hi y hy
    apply floor_eq_of_zmod _ _ _ (hcode 0 hi y hy)
    have hf := f.2.2 y
    have hg := g.2.2 y
    rw [Set.mem_Icc] at hf hg
    simp only [pow_zero, mul_one]
    rw [abs_lt]; constructor <;> linarith [hf.1, hf.2, hg.1, hg.2]
  | succ i ih =>
    intro hi z hz
    apply floor_eq_of_zmod _ _ _ (hcode (i+1) hi z hz)
    obtain ⟨y, hy, hzy⟩ := hs i (by omega) z
    have hfl := ih (by omega) y hy
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have hf := f.2.1.dist_le_mul z y
    have hg := g.2.1.dist_le_mul z y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hf hg
    have hp : (0:ℝ) < 2^i := by positivity
    have hd : dist z y * 2^i ≤ 1 := by
      calc dist z y * 2^i ≤ mesh i * 2^i := mul_le_mul_of_nonneg_right hzy hp.le
        _ = 1 := mesh_mul i
    rw [abs_lt] at h1
    rw [abs_le] at hf hg
    have a1 := mul_le_mul_of_nonneg_right hf.1 hp.le
    have a2 := mul_le_mul_of_nonneg_right hf.2 hp.le
    have a3 := mul_le_mul_of_nonneg_right hg.1 hp.le
    have a4 := mul_le_mul_of_nonneg_right hg.2 hp.le
    rw [abs_lt, pow_succ]
    constructor <;> nlinarith [h1.1, h1.2]

lemma close_of_code (X : Type) [MetricSpace X] (n : ℕ) (s : ℕ → Finset X)
    (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) (f g : Lip X)
    (hcode : ∀ i ≤ n, ∀ y ∈ s i,
      ((⌊f.1 y * 2^i⌋ : ℤ) : ZMod 8) = ((⌊g.1 y * 2^i⌋ : ℤ) : ZMod 8)) :
    ∀ x, |f.1 x - g.1 x| ≤ 3 * mesh n := by
  intro x
  obtain ⟨y, hy, hxy⟩ := hs n le_rfl x
  have hfl := floors_eq X n s hs f g hcode n le_rfl y hy
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  have hf := f.2.1.dist_le_mul x y
  have hg := g.2.1.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hf hg
  have hp : (0:ℝ) < 2^n := by positivity
  have h2 : |f.1 y - g.1 y| < mesh n := by
    rw [← sub_mul, abs_mul, abs_of_pos hp] at h1
    have h3 : |f.1 y - g.1 y| * 2^n < mesh n * 2^n := by
      rw [mesh_mul n]; exact h1
    exact lt_of_mul_lt_mul_right h3 hp.le
  rw [abs_le] at hf hg ⊢
  rw [abs_lt] at h2
  constructor <;> linarith [hf.1, hf.2, hg.1, hg.2, h2.1, h2.2]

/-- Part 1: the multiscale upper bound. -/
lemma part1 (X : Type) [MetricSpace X] (n : ℕ) (s : ℕ → Finset X)
    (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) :
    FunCover (X:=X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n+1), (s i).card)) := by
  classical
  let code : Lip X → ((p : Σ i : Fin (n+1), {y // y ∈ s i}) → ZMod 8) :=
    fun f p => ((⌊f.1 p.2.1 * 2^(p.1 : ℕ)⌋ : ℤ) : ZMod 8)
  have zeroLip : Lip X := ⟨fun _ => 0, (LipschitzWith.const (0:ℝ)).weaken zero_le_one, fun _ => by simp⟩
  let rep : ((p : Σ i : Fin (n+1), {y // y ∈ s i}) → ZMod 8) → Lip X :=
    fun c => if h : ∃ f, code f = c then h.choose else zeroLip
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · calc (Finset.univ.image rep).card
        ≤ (Finset.univ : Finset ((p : Σ i : Fin (n+1), {y // y ∈ s i}) → ZMod 8)).card :=
          Finset.card_image_le
      _ = 8 ^ (∑ i ∈ Finset.range (n+1), (s i).card) := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_sigma]
        congr 1
        simp only [Fintype.card_coe]
        exact Fin.sum_univ_eq_sum_range (fun i => (s i).card) (n+1)
  · intro f
    refine ⟨rep (code f), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ f', code f' = code f := ⟨f, rfl⟩
    have hrep : code (rep (code f)) = code f := by
      simp only [rep, dif_pos hex]
      exact hex.choose_spec
    apply close_of_code X n s hs f (rep (code f))
    intro i hi y hy
    have := congrFun hrep ⟨⟨i, by omega⟩, ⟨y, hy⟩⟩
    exact this.symm

lemma funCover_mono (X : Type) [MetricSpace X] (r : ℝ) (M N : ℕ) (h : M ≤ N)
    (hc : FunCover (X:=X) r M) : FunCover (X:=X) r N := by
  obtain ⟨s, hs, hs2⟩ := hc
  exact ⟨s, hs.trans h, hs2⟩

lemma sum_pow_le (K : ℕ) (hK : 2 ≤ K) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), K^i ≤ 2 * K^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : K^n * 2 ≤ K^n * K := Nat.mul_le_mul_left _ hK
    linarith

/-- Part 2: the doubling-space upper bound. -/
lemma part2 (X : Type) [MetricSpace X] [Nonempty X] (hdiam : ∀ x y : X, dist x y ≤ 1)
    (K : ℕ) (hK : 2 ≤ K)
    (hd : ∀ (x : X) (r : ℝ), 0 < r → ∃ s : Finset X, s.card ≤ K ∧
        ∀ y : X, dist y x ≤ r → ∃ z ∈ s, dist y z ≤ r / 2) (n : ℕ) :
    FunCover (X:=X) (3 * mesh n) (8 ^ (2 * K ^ n)) := by
  classical
  have hnet : ∀ i : ℕ, ∃ s : Finset X, s.card ≤ K^i ∧ BaseCover (mesh i) s := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x0⟩ := ‹Nonempty X›
      refine ⟨{x0}, by simp, ?_⟩
      intro x
      refine ⟨x0, Finset.mem_singleton_self _, ?_⟩
      rw [mesh_eq]; simpa using hdiam x x0
    | succ i ih =>
      obtain ⟨s, hs1, hs2⟩ := ih
      choose D hD1 hD2 using fun x => hd x (mesh i) (mesh_pos i)
      refine ⟨s.biUnion D, ?_, ?_⟩
      · calc (s.biUnion D).card ≤ s.card * K :=
              Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => hD1 a)
          _ ≤ K^i * K := Nat.mul_le_mul_right _ hs1
          _ = K^(i+1) := (pow_succ _ _).symm
      · intro y
        obtain ⟨x, hx, hyx⟩ := hs2 y
        obtain ⟨z, hz, hyz⟩ := hD2 x y hyx
        refine ⟨z, Finset.mem_biUnion.mpr ⟨x, hx, hz⟩, ?_⟩
        rw [mesh_succ i] at hyz
        linarith
  choose s hs1 hs2 using hnet
  have h1 := part1 X n s (fun i _ => hs2 i)
  apply funCover_mono X _ _ _ _ h1
  apply Nat.pow_le_pow_right (by norm_num)
  calc ∑ i ∈ Finset.range (n+1), (s i).card
      ≤ ∑ i ∈ Finset.range (n+1), K^i := Finset.sum_le_sum (fun i _ => hs1 i)
    _ ≤ 2 * K^n := sum_pow_le K hK n

end OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  intro X _ _ hdiam
  exact ⟨fun n s hs => OMAaux.part1 X n s hs,
    fun K hK hd n => OMAaux.part2 X hdiam K hK hd n,
    fun r t hr hr1 hsep => OMAaux.part3 X r t hr hr1 hsep⟩
