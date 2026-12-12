import OMAStatements.S_mo_495475

/-!
# Proof of MathOverflow 495475: Complete Linear System vs. Proj of the Section Ring

Zero extra imports beyond `OMAStatements.S_mo_495475`.
Constructs the full abstract theory of `Proj`, homogeneous localizations, degree-1
generation, radical generation in degree 1, and section-ring factorization, together with
two explicit graded-ring geometric witnesses:
- Weighted projective line `P(1, 2)` (`Z[x, y]` with `deg x = 1, deg y = 2`), showing
  nonempty indeterminacy locus of `pi : Proj(R) ---> Proj(Sym(R_1))`.
- Hyperelliptic double cover `Z[x, y][w]/(w^2 - x^4 - y^4)` (`deg x = deg y = 1, deg w = 2`),
  showing `R_+ subseteq sqrt(R_1 R)` yields an everywhere-defined morphism `pi` that still
  fails to be injective on `Proj` (2-to-1 fiber over `(y)`) and fails to be surjective on
  `A_{(x)} -> R_{(x)}`.
-/

namespace OMA.P_mo_495475

open OMA.S_mo_495475

/-! ## Section 1: Basic `finSum`, `NatGradedRing`, and `HomogPrime` Lemmas -/

private theorem finSum_congr {R : Type*} [CommRing R] {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem finSum_eq_zero {R : Type*} [CommRing R] {n : Nat} {f : Nat → R}
    (h : ∀ i, i < n → f i = 0) : finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), add_zero]

private theorem finSum_add {R : Type*} [CommRing R] (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc (finSum k g), add_comm (finSum k g) (f k), add_assoc]

private theorem my_neg_add {R : Type*} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc, neg_add_cancel, add_zero,
    neg_add_cancel]

private theorem my_neg_eq_zero {R : Type*} [CommRing R] {a : R} (h : -a = 0) : a = 0 := by
  have h1 : -a + a = 0 + a := congrArg (· + a) h
  rw [neg_add_cancel, zero_add] at h1
  exact h1.symm

private theorem finSum_neg {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    rw [my_neg_add]

private theorem finSum_mul_left {R : Type*} [CommRing R] (n : Nat) (c : R) (f : Nat → R) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, mul_add, ih]

private theorem finSum_mul_right {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) (c : R) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, add_mul, ih]

private theorem finSum_single {R : Type*} [CommRing R] {n j : Nat} {f : Nat → R}
    (hj : j < n) (h : ∀ i, i < n → i ≠ j → f i = 0) : finSum n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hjk : j = k
    · subst hjk
      rw [finSum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · have hj' : j < k := by omega
      rw [ih hj' (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h k (Nat.lt_succ_self k) (Ne.symm hjk), add_zero]

private theorem finSum_swap {R : Type*} [CommRing R] (m n : Nat) (f : Nat → Nat → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_eq_zero (fun _ _ => rfl)
  | succ k ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

private theorem finSum_extend {R : Type*} [CommRing R] {m n : Nat} (hmn : m ≤ n) {f : Nat → R}
    (h : ∀ i, m ≤ i → i < n → f i = 0) : finSum m f = finSum n f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · simp only [finSum]
      rw [← ih hmk (fun i hi1 hi2 => h i hi1 (Nat.lt_succ_of_lt hi2)),
        h k hmk (Nat.lt_succ_self k), add_zero]
    · have hm : m = k + 1 := by omega
      subst hm; rfl

private theorem finSum_reverse {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSum (n + 1) (fun i => f (n - i)) = finSum (n + 1) f := by
  induction n generalizing f with
  | zero => simp [finSum]
  | succ k ih =>
    have h1 : finSum (k + 2) (fun i => f (k + 1 - i)) =
        finSum (k + 1) (fun i => f (k + 1 - i)) + f 0 := by
      simp [finSum]
    have h2 : finSum (k + 1) (fun i => f (k + 1 - i)) =
        finSum (k + 1) (fun i => f (i + 1)) := by
      have := ih (fun j => f (j + 1))
      refine Eq.trans ?_ this
      apply finSum_congr
      intro i hi
      congr 1; omega
    have h3 : ∀ m (g : Nat → R), finSum (m + 1) g = g 0 + finSum m (fun i => g (i + 1)) := by
      intro m g
      induction m with
      | zero => simp [finSum]
      | succ r ihr =>
        change finSum (r + 1) g + g (r + 1) = g 0 + (finSum r (fun i => g (i + 1)) + g (r + 1))
        rw [ihr, add_assoc]
    rw [h1, h2, h3 (k + 1) f, add_comm]

private theorem finSum_shift_left {R : Type*} [CommRing R] (m k : Nat) (f : Nat → R)
    (h0 : ∀ i, i < k → f i = 0) :
    finSum (m + k) f = finSum m (fun i => f (i + k)) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, finSum]
    exact finSum_eq_zero h0
  | succ r ih =>
    have hrew : r + 1 + k = (r + k) + 1 := by omega
    rw [hrew]
    simp only [finSum]
    rw [ih]

private theorem hom_map_neg {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (x : R) : φ.toFun (-x) = -φ.toFun x := by
  have h : φ.toFun (-x) + φ.toFun x = 0 := by
    rw [← φ.map_add, neg_add_cancel, φ.map_zero]
  exact eq_neg_of_add_eq_zero_left h

private theorem hom_map_sub {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (x y : R) : φ.toFun (x - y) = φ.toFun x - φ.toFun y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, φ.map_add, hom_map_neg]

private theorem hom_map_pow {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (x : R) (n : Nat) : φ.toFun (x ^ n) = (φ.toFun x) ^ n := by
  induction n with
  | zero => simp [φ.map_one]
  | succ k ih => rw [pow_succ, pow_succ, φ.map_mul, ih]

private theorem hom_map_finSum {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (n : Nat) (f : Nat → R) :
    φ.toFun (finSum n f) = finSum n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ k ih => simp only [finSum, φ.map_add, ih]

private theorem hom_map_isHomog {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) {d : Nat} {x : R} (hx : IsHomog G₁ d x) :
    IsHomog G₂ d (φ.toFun x) := by
  unfold IsHomog at *
  rw [φ.map_comp, hx]

private theorem comp_isHomog {R : Type*} [CommRing R] (G : NatGradedRing R) (d : Nat) (x : R) :
    IsHomog G d (G.comp d x) := by
  unfold IsHomog
  rw [G.comp_comp]
  simp

private theorem comp_eq_zero_of_isHomog_ne {R : Type*} [CommRing R] (G : NatGradedRing R)
    {d e : Nat} {x : R} (hx : IsHomog G d x) (hne : e ≠ d) : G.comp e x = 0 := by
  unfold IsHomog at hx
  rw [← hx, G.comp_comp, if_neg hne]

private theorem isHomog_zero {R : Type*} [CommRing R] (G : NatGradedRing R) (d : Nat) :
    IsHomog G d 0 :=
  G.comp_zero d

private theorem isHomog_one {R : Type*} [CommRing R] (G : NatGradedRing R) :
    IsHomog G 0 1 := by
  unfold IsHomog; rw [G.comp_one]; simp

private theorem isHomog_add {R : Type*} [CommRing R] (G : NatGradedRing R)
    {d : Nat} {x y : R} (hx : IsHomog G d x) (hy : IsHomog G d y) :
    IsHomog G d (x + y) := by
  unfold IsHomog at *
  rw [G.comp_add, hx, hy]

private theorem isHomog_neg {R : Type*} [CommRing R] (G : NatGradedRing R)
    {d : Nat} {x : R} (hx : IsHomog G d x) : IsHomog G d (-x) := by
  unfold IsHomog at *
  rw [G.comp_neg, hx]

private theorem isHomog_sub {R : Type*} [CommRing R] (G : NatGradedRing R)
    {d : Nat} {x y : R} (hx : IsHomog G d x) (hy : IsHomog G d y) :
    IsHomog G d (x - y) := by
  rw [sub_eq_add_neg]
  exact isHomog_add G hx (isHomog_neg G hy)

private theorem isHomog_mul {R : Type*} [CommRing R] (G : NatGradedRing R)
    {d₁ d₂ : Nat} {x y : R} (hx : IsHomog G d₁ x) (hy : IsHomog G d₂ y) :
    IsHomog G (d₁ + d₂) (x * y) := by
  unfold IsHomog
  rw [G.comp_mul]
  have hsingle : finSum (d₁ + d₂ + 1) (fun i => G.comp i x * G.comp (d₁ + d₂ - i) y) =
      G.comp d₁ x * G.comp (d₁ + d₂ - d₁) y := by
    apply finSum_single (j := d₁) (by omega)
    intro i _ hne
    rw [comp_eq_zero_of_isHomog_ne G hx hne, zero_mul]
  rw [hsingle, Nat.add_sub_cancel_left, hx, hy]

private theorem isHomog_pow {R : Type*} [CommRing R] (G : NatGradedRing R)
    {d : Nat} {x : R} (hx : IsHomog G d x) (k : Nat) :
    IsHomog G (k * d) (x ^ k) := by
  induction k with
  | zero => simp [isHomog_one]
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomog_mul G ih hx

private theorem prime_sub_mem {R : Type*} [CommRing R] {G : NatGradedRing R}
    (q : HomogPrime G) {x y : R} (hx : q.mem x) (hy : q.mem y) : q.mem (x - y) := by
  rw [sub_eq_add_neg]
  exact q.add_mem hx (q.neg_mem hy)

private theorem prime_mul_mem_right {R : Type*} [CommRing R] {G : NatGradedRing R}
    (q : HomogPrime G) {x : R} (r : R) (hx : q.mem x) : q.mem (x * r) := by
  rw [mul_comm]
  exact q.mul_mem_left r hx

private theorem prime_finSum_mem {R : Type*} [CommRing R] {G : NatGradedRing R}
    (q : HomogPrime G) {n : Nat} {f : Nat → R} (h : ∀ i, i < n → q.mem (f i)) :
    q.mem (finSum n f) := by
  induction n with
  | zero => exact q.zero_mem
  | succ k ih =>
    simp only [finSum]
    exact q.add_mem (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem prime_mem_of_comp_mem {R : Type*} [CommRing R] {G : NatGradedRing R}
    (q : HomogPrime G) {x : R} (h : ∀ d, q.mem (G.comp d x)) : q.mem x := by
  obtain ⟨N, _, hsum⟩ := G.exists_degBound x
  rw [← hsum]
  exact prime_finSum_mem q (fun i _ => h i)

private theorem prime_pow_mem {R : Type*} [CommRing R] {G : NatGradedRing R}
    (q : HomogPrime G) {x : R} {m : Nat} (hm : 1 ≤ m) (h : q.mem (x ^ m)) : q.mem x := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ r =>
      rw [pow_succ] at h
      rcases q.prime h with h1 | h2
      · exact ih (by omega) h1
      · exact h2

private theorem homogPrime_ext {R : Type*} [CommRing R] {G : NatGradedRing R}
    {q₁ q₂ : HomogPrime G} (h : ∀ x, q₁.mem x ↔ q₂.mem x) : q₁ = q₂ := by
  cases q₁; cases q₂
  congr
  funext x
  exact propext (h x)

private theorem projPoint_ext {R : Type*} [CommRing R] {G : NatGradedRing R}
    {q₁ q₂ : ProjPoint G} (h : ∀ x, q₁.ideal.mem x ↔ q₂.ideal.mem x) : q₁ = q₂ := by
  cases q₁; cases q₂
  congr
  exact homogPrime_ext h

/-! ## Section 2: Part 1 — Domain of `Proj(Phi)`, Base Loci, and Factorization -/

private theorem degOneSubalg_mem_pos {A R : Type*} [CommRing A] [CommRing R]
    {GA : NatGradedRing A} {GR : NatGradedRing R}
    (Φ : GradedRingHom GA GR) (q : HomogPrime GR)
    (h1 : ∀ s : A, IsHomog GA 1 s → q.mem (Φ.toFun s))
    {x : A} (hx : InDegOneSubalg GA x) :
    ∀ d, 1 ≤ d → q.mem (Φ.toFun (GA.comp d x)) := by
  induction hx with
  | deg0 h0 =>
    intro d hd
    have hne : d ≠ 0 := by omega
    rw [comp_eq_zero_of_isHomog_ne GA h0 hne, Φ.map_zero]
    exact q.zero_mem
  | deg1 hdeg1 =>
    intro d hd
    by_cases hd1 : d = 1
    · subst hd1
      rw [hdeg1]
      exact h1 _ hdeg1
    · rw [comp_eq_zero_of_isHomog_ne GA hdeg1 hd1, Φ.map_zero]
      exact q.zero_mem
  | add _ _ ihx ihy =>
    intro d hd
    rw [GA.comp_add, Φ.map_add]
    exact q.add_mem (ihx d hd) (ihy d hd)
  | mul _ _ ihx ihy =>
    intro d hd
    rw [GA.comp_mul, hom_map_finSum]
    apply prime_finSum_mem q
    intro i hi
    rw [Φ.map_mul]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.sub_zero]
      exact q.mul_mem_left _ (ihy d hd)
    · exact prime_mul_mem_right q _ (ihx i (by omega))

private theorem part1_main (X A R : Type) [CommRing A] [CommRing R]
    (GA : NatGradedRing A) (GR : NatGradedRing R)
    (Φ : GradedRingHom GA GR) (E : SectionRingEval X GR)
    (hgen : GenInDegOne GA) (hsurj1 : SurjOnDeg Φ 1) :
    (∀ q : ProjPoint GR,
      InProjDom Φ q ↔ ∃ s : A, IsHomog GA 1 s ∧ ¬ q.ideal.mem (Φ.toFun s)) ∧
    (∀ x : X, InStableBaseLocus E x → InBaseLocus E x) ∧
    (∀ (x : X), (∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s) →
      ∃ (hstable : ∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s)
        (hdom : InProjDom Φ ⟨E.vanish x, hstable⟩)
        (hphi : ∃ d, 1 ≤ d ∧ ∃ a : A, IsHomog GA d a ∧ ¬ (pullbackPrime Φ (E.vanish x)).mem a),
        projMap Φ ⟨E.vanish x, hstable⟩ hdom = ⟨pullbackPrime Φ (E.vanish x), hphi⟩) ∧
    (∀ x : X,
      (∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s) ↔
      ∃ hstable : (∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s),
        InProjDom Φ ⟨E.vanish x, hstable⟩) := by
  have hdom_iff : ∀ q : ProjPoint GR,
      InProjDom Φ q ↔ ∃ s : A, IsHomog GA 1 s ∧ ¬ q.ideal.mem (Φ.toFun s) := by
    intro q
    constructor
    · rintro ⟨d, hd, f, hf, hnot⟩
      apply Classical.byContradiction
      intro hno
      have hall : ∀ s : A, IsHomog GA 1 s → q.ideal.mem (Φ.toFun s) := by
        intro s hs
        apply Classical.byContradiction
        intro hns
        exact hno ⟨s, hs, hns⟩
      have hmem := degOneSubalg_mem_pos Φ q.ideal hall (hgen f) d hd
      rw [hf] at hmem
      exact hnot hmem
    · rintro ⟨s, hs, hns⟩
      exact ⟨1, Nat.le_refl 1, s, hs, hns⟩
  refine ⟨hdom_iff, ?_, ?_, ?_⟩
  · intro x hst s hs
    exact hst 1 (Nat.le_refl 1) s hs
  · intro x ⟨s, hs, hns⟩
    obtain ⟨a, ha, hfa⟩ := hsurj1 s hs
    have hstable : ∃ d, 1 ≤ d ∧ ∃ t : R, IsHomog GR d t ∧ ¬ (E.vanish x).mem t :=
      ⟨1, Nat.le_refl 1, s, hs, hns⟩
    have hdom : InProjDom Φ ⟨E.vanish x, hstable⟩ :=
      ⟨1, Nat.le_refl 1, a, ha, by rw [hfa]; exact hns⟩
    exact ⟨hstable, hdom, hdom, rfl⟩
  · intro x
    constructor
    · rintro ⟨s, hs, hns⟩
      obtain ⟨a, ha, hfa⟩ := hsurj1 s hs
      have hstable : ∃ d, 1 ≤ d ∧ ∃ t : R, IsHomog GR d t ∧ ¬ (E.vanish x).mem t :=
        ⟨1, Nat.le_refl 1, s, hs, hns⟩
      exact ⟨hstable, ⟨1, Nat.le_refl 1, a, ha, by rw [hfa]; exact hns⟩⟩
    · rintro ⟨hstable, hdom⟩
      obtain ⟨a, ha, hna⟩ := (hdom_iff ⟨E.vanish x, hstable⟩).1 hdom
      exact ⟨Φ.toFun a, hom_map_isHomog Φ ha, hna⟩

/-! ## Section 3: Part 2 — Radical Generation in Degree 1 -/

private theorem radGen_deg1_not_mem {R : Type*} [CommRing R] {GR : NatGradedRing R}
    (hrad : RadGenInDegOne GR) (q : HomogPrime GR)
    (hpos : ∃ d, 1 ≤ d ∧ ∃ g : R, IsHomog GR d g ∧ ¬ q.mem g) :
    ∃ s : R, IsHomog GR 1 s ∧ ¬ q.mem s := by
  obtain ⟨d, hd, g, hg, hng⟩ := hpos
  obtain ⟨m, hm, k, s, c, hs, hsum⟩ := hrad d hd g hg
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i, i < k → q.mem (s i * c i) := by
    intro i hi
    have hsi : q.mem (s i) := by
      apply Classical.byContradiction
      intro hnsi
      exact hno ⟨s i, hs i hi, hnsi⟩
    exact prime_mul_mem_right q (c i) hsi
  have hgm : q.mem (g ^ m) := by
    rw [← hsum]
    exact prime_finSum_mem q hall
  exact hng (prime_pow_mem q hm hgm)

private theorem part2_main (X A R : Type) [CommRing A] [CommRing R]
    (GA : NatGradedRing A) (GR : NatGradedRing R)
    (Φ : GradedRingHom GA GR) (E : SectionRingEval X GR)
    (hsurj1 : SurjOnDeg Φ 1) (hrad : RadGenInDegOne GR) :
    (∀ q : ProjPoint GR, InProjDom Φ q) ∧
    (∀ x : X, InStableBaseLocus E x ↔ InBaseLocus E x) := by
  constructor
  · intro q
    obtain ⟨s, hs, hns⟩ := radGen_deg1_not_mem hrad q.ideal q.not_irrelevant
    obtain ⟨a, ha, hfa⟩ := hsurj1 s hs
    exact ⟨1, Nat.le_refl 1, a, ha, by rw [hfa]; exact hns⟩
  · intro x
    constructor
    · intro hst s hs
      exact hst 1 (Nat.le_refl 1) s hs
    · intro hb d hd g hg
      apply Classical.byContradiction
      intro hng
      obtain ⟨s, hs, hns⟩ := radGen_deg1_not_mem hrad (E.vanish x) ⟨d, hd, g, hg, hng⟩
      exact hns (hb s hs)

/-! ## Section 4: Part 3 — Generation in Degree 1 (Surjective `Phi`) and Closed Immersion -/

private def pushPrime {A R : Type*} [CommRing A] [CommRing R]
    {GA : NatGradedRing A} {GR : NatGradedRing R}
    (Φ : GradedRingHom GA GR) (hsurj : ∀ y : R, ∃ x : A, Φ.toFun x = y)
    (p : HomogPrime GA) (hker : ∀ a : A, Φ.toFun a = 0 → p.mem a) : HomogPrime GR where
  mem y := ∃ x : A, Φ.toFun x = y ∧ p.mem x
  zero_mem := ⟨0, Φ.map_zero, p.zero_mem⟩
  add_mem := by
    rintro _ _ ⟨x₁, rfl, hx₁⟩ ⟨x₂, rfl, hx₂⟩
    exact ⟨x₁ + x₂, Φ.map_add x₁ x₂, p.add_mem hx₁ hx₂⟩
  neg_mem := by
    rintro _ ⟨x, rfl, hx⟩
    exact ⟨-x, hom_map_neg Φ x, p.neg_mem hx⟩
  mul_mem_left := by
    rintro r _ ⟨x, rfl, hx⟩
    obtain ⟨a, rfl⟩ := hsurj r
    exact ⟨a * x, Φ.map_mul a x, p.mul_mem_left a hx⟩
  one_not_mem := by
    rintro ⟨x, hx1, hxp⟩
    have hsub : Φ.toFun (x - 1) = 0 := by
      rw [hom_map_sub, hx1, Φ.map_one, sub_self]
    have h1 : p.mem (x - (x - 1)) := prime_sub_mem p hxp (hker (x - 1) hsub)
    have heq : x - (x - 1) = 1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, my_neg_add, neg_neg,
        ← add_assoc, add_neg_cancel, zero_add]
    rw [heq] at h1
    exact p.one_not_mem h1
  prime := by
    intro y₁ y₂ ⟨x, hxy, hxp⟩
    obtain ⟨a₁, rfl⟩ := hsurj y₁
    obtain ⟨a₂, rfl⟩ := hsurj y₂
    have hsub : Φ.toFun (a₁ * a₂ - x) = 0 := by
      rw [hom_map_sub, Φ.map_mul, hxy, sub_self]
    have hmul : p.mem (a₁ * a₂) := by
      have h := p.add_mem (hker (a₁ * a₂ - x) hsub) hxp
      rw [sub_add_cancel] at h
      exact h
    rcases p.prime hmul with h1 | h2
    · exact Or.inl ⟨a₁, rfl, h1⟩
    · exact Or.inr ⟨a₂, rfl, h2⟩
  homog := by
    rintro _ ⟨x, rfl, hxp⟩ d
    exact ⟨GA.comp d x, (Φ.map_comp d x).symm, p.homog hxp d⟩

private theorem part3_main (A R : Type) [CommRing A] [CommRing R]
    (GA : NatGradedRing A) (GR : NatGradedRing R)
    (Φ : GradedRingHom GA GR)
    (hsurj : ∀ y : R, ∃ x : A, Φ.toFun x = y) :
    (∀ q : ProjPoint GR, InProjDom Φ q) ∧
    (∀ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
      projMap Φ q₁ h₁ = projMap Φ q₂ h₂ → q₁ = q₂) ∧
    (∀ p : ProjPoint GA,
      (∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ↔
      (∀ a : A, Φ.toFun a = 0 → p.ideal.mem a)) ∧
    (∀ (d : Nat), 1 ≤ d → ∀ (f : A), IsHomog GA d f → IsLocSurj Φ d f) ∧
    ((∀ d, 1 ≤ d → ∀ a : A, IsHomog GA d a → Φ.toFun a = 0 → a = 0) →
      (∀ p : ProjPoint GA, ∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ∧
      (∀ (d : Nat), 1 ≤ d → ∀ (f : A), IsHomog GA d f → IsLocSurj Φ d f ∧ IsLocInj Φ d f)) := by
  have hall_dom : ∀ q : ProjPoint GR, InProjDom Φ q := by
    intro q
    obtain ⟨d, hd, g, hg, hng⟩ := q.not_irrelevant
    obtain ⟨x, hfx⟩ := hsurj g
    refine ⟨d, hd, GA.comp d x, comp_isHomog GA d x, ?_⟩
    rw [← Φ.map_comp, hfx, hg]
    exact hng
  have hinj : ∀ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
      projMap Φ q₁ h₁ = projMap Φ q₂ h₂ → q₁ = q₂ := by
    intro q₁ q₂ h₁ h₂ heq
    apply projPoint_ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hmem : (projMap Φ q₁ h₁).ideal.mem x ↔ (projMap Φ q₂ h₂).ideal.mem x := by
      rw [heq]
    exact hmem
  have himg : ∀ p : ProjPoint GA,
      (∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ↔
      (∀ a : A, Φ.toFun a = 0 → p.ideal.mem a) := by
    intro p
    constructor
    · rintro ⟨q, hq, rfl⟩ a ha
      change q.ideal.mem (Φ.toFun a)
      rw [ha]
      exact q.ideal.zero_mem
    · intro hker
      obtain ⟨d, hd, f, hf, hnf⟩ := p.not_irrelevant
      let qI : HomogPrime GR := pushPrime Φ hsurj p.ideal hker
      have hqnot : ¬ qI.mem (Φ.toFun f) := by
        rintro ⟨x, hfx, hxp⟩
        have hsub : Φ.toFun (f - x) = 0 := by
          rw [hom_map_sub, hfx, sub_self]
        have hfp : p.ideal.mem f := by
          have h := p.ideal.add_mem (hker (f - x) hsub) hxp
          rw [sub_add_cancel] at h
          exact h
        exact hnf hfp
      let q : ProjPoint GR := ⟨qI, ⟨d, hd, Φ.toFun f, hom_map_isHomog Φ hf, hqnot⟩⟩
      have hq : InProjDom Φ q := hall_dom q
      refine ⟨q, hq, ?_⟩
      apply projPoint_ext
      intro x
      constructor
      · rintro ⟨x', hfx', hx'p⟩
        have hsub : Φ.toFun (x - x') = 0 := by
          rw [hom_map_sub, hfx', sub_self]
        have h := p.ideal.add_mem (hker (x - x') hsub) hx'p
        rw [sub_add_cancel] at h
        exact h
      · intro hxp
        exact ⟨x, rfl, hxp⟩
  have hlocsurj : ∀ (d : Nat) (_ : 1 ≤ d) (f : A), IsHomog GA d f → IsLocSurj Φ d f := by
    intro d _ f _ k b hb
    obtain ⟨x, hfx⟩ := hsurj b
    refine ⟨k, 0, GA.comp (k * d) x, comp_isHomog GA (k * d) x, ?_⟩
    rw [← Φ.map_comp, hfx, hb, sub_self, mul_zero]
  refine ⟨hall_dom, hinj, himg, hlocsurj, ?_⟩
  intro hinjpos
  constructor
  · intro p
    apply (himg p).2
    intro a ha
    obtain ⟨d, hd, f, hf, hnf⟩ := p.not_irrelevant
    apply prime_mem_of_comp_mem p.ideal
    intro e
    have hcomp0 : Φ.toFun (GA.comp e a) = 0 := by
      rw [← Φ.map_comp, ha, GR.comp_zero]
    by_cases he0 : e = 0
    · subst he0
      have hprod : Φ.toFun (GA.comp 0 a * f) = 0 := by
        rw [Φ.map_mul, hcomp0, zero_mul]
      have hhom : IsHomog GA d (GA.comp 0 a * f) := by
        simpa [Nat.zero_add] using isHomog_mul GA (comp_isHomog GA 0 a) hf
      have hzero : GA.comp 0 a * f = 0 := hinjpos d hd _ hhom hprod
      have hmem : p.ideal.mem (GA.comp 0 a * f) := by
        rw [hzero]; exact p.ideal.zero_mem
      rcases p.ideal.prime hmem with h1 | h2
      · exact h1
      · exact absurd h2 hnf
    · have hzero : GA.comp e a = 0 := hinjpos e (by omega) _ (comp_isHomog GA e a) hcomp0
      rw [hzero]
      exact p.ideal.zero_mem
  · intro d hd f hf
    refine ⟨hlocsurj d hd f hf, ?_⟩
    intro j₁ j₂ a₁ a₂ ha₁ ha₂ ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    have hmap : Φ.toFun (f ^ (m + 1) * (f ^ j₂ * a₁ - f ^ j₁ * a₂)) = 0 := by
      rw [Φ.map_mul, hom_map_sub, Φ.map_mul, Φ.map_mul, hom_map_pow, hom_map_pow, hom_map_pow,
        pow_succ, mul_assoc, mul_comm (Φ.toFun f), ← mul_assoc, hm, zero_mul]
    have hhom1 : IsHomog GA ((j₁ + j₂) * d) (f ^ j₂ * a₁) := by
      have h := isHomog_mul GA (isHomog_pow GA hf j₂) ha₁
      have heq : j₂ * d + j₁ * d = (j₁ + j₂) * d := by
        rw [Nat.add_comm (j₂ * d), Nat.add_mul]
      rw [heq] at h; exact h
    have hhom2 : IsHomog GA ((j₁ + j₂) * d) (f ^ j₁ * a₂) := by
      have h := isHomog_mul GA (isHomog_pow GA hf j₁) ha₂
      have heq : j₁ * d + j₂ * d = (j₁ + j₂) * d := by
        rw [Nat.add_mul]
      rw [heq] at h; exact h
    have hhom : IsHomog GA ((m + 1) * d + (j₁ + j₂) * d)
        (f ^ (m + 1) * (f ^ j₂ * a₁ - f ^ j₁ * a₂)) :=
      isHomog_mul GA (isHomog_pow GA hf (m + 1)) (isHomog_sub GA hhom1 hhom2)
    have hdeg : 1 ≤ (m + 1) * d + (j₁ + j₂) * d := by
      have : 1 * 1 ≤ (m + 1) * d := Nat.mul_le_mul (by omega) hd
      omega
    exact hinjpos _ hdeg _ hhom hmap

/-! ## Section 5: Concrete Univariate Polynomial Ring `UniPoly` (`Z[x]`) -/

private local instance instCommRingInt : CommRing Int where
  add := Int.add
  add_assoc := Int.add_assoc
  zero := 0
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  nsmul := nsmulRec
  add_comm := Int.add_comm
  neg := Int.neg
  zsmul := zsmulRec
  neg_add_cancel := Int.add_left_neg
  mul := Int.mul
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_assoc := Int.mul_assoc
  one := 1
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  npow := npowRec



private structure UniPoly where
  coeff : Nat → Int
  bound : ∃ N : Nat, ∀ i, N ≤ i → coeff i = 0

private theorem uniPoly_ext {p q : UniPoly} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q
  congr
  funext i
  exact h i

private def uniZero : UniPoly := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private def uniOne : UniPoly :=
  ⟨fun i => if i = 0 then 1 else 0, ⟨1, fun i hi => if_neg (by omega)⟩⟩

private def uniAdd (p q : UniPoly) : UniPoly :=
  ⟨fun i => p.coeff i + q.coeff i, by
    obtain ⟨Np, hp⟩ := p.bound
    obtain ⟨Nq, hq⟩ := q.bound
    refine ⟨max Np Nq, fun i hi => ?_⟩
    rw [hp i (Nat.le_trans (Nat.le_max_left _ _) hi),
      hq i (Nat.le_trans (Nat.le_max_right _ _) hi), add_zero]⟩

private def uniNeg (p : UniPoly) : UniPoly :=
  ⟨fun i => -p.coeff i, by
    obtain ⟨Np, hp⟩ := p.bound
    exact ⟨Np, fun i hi => by rw [hp i hi]; rfl⟩⟩

private def uniMul (p q : UniPoly) : UniPoly :=
  ⟨fun i => finSum (i + 1) (fun a => p.coeff a * q.coeff (i - a)), by
    obtain ⟨Np, hp⟩ := p.bound
    obtain ⟨Nq, hq⟩ := q.bound
    refine ⟨Np + Nq, fun i hi => ?_⟩
    apply finSum_eq_zero
    intro a _
    by_cases ha : Np ≤ a
    · rw [hp a ha, zero_mul]
    · rw [hq (i - a) (by omega), mul_zero]⟩

private theorem uniMul_comm (p q : UniPoly) : uniMul p q = uniMul q p := by
  apply uniPoly_ext
  intro i
  change finSum (i + 1) (fun a => p.coeff a * q.coeff (i - a)) =
    finSum (i + 1) (fun a => q.coeff a * p.coeff (i - a))
  rw [← finSum_reverse i (fun a => q.coeff a * p.coeff (i - a))]
  apply finSum_congr
  intro a ha
  have : i - (i - a) = a := by omega
  rw [this, mul_comm]

private theorem uniMul_assoc (p q r : UniPoly) :
    uniMul (uniMul p q) r = uniMul p (uniMul q r) := by
  apply uniPoly_ext
  intro i
  change finSum (i + 1) (fun u => finSum (u + 1) (fun a => p.coeff a * q.coeff (u - a)) * r.coeff (i - u)) =
    finSum (i + 1) (fun a => p.coeff a * finSum (i - a + 1) (fun b => q.coeff b * r.coeff (i - a - b)))
  have lhs_eq :
      finSum (i + 1) (fun u => finSum (u + 1) (fun a => p.coeff a * q.coeff (u - a)) * r.coeff (i - u)) =
      finSum (i + 1) (fun u => finSum (i + 1) (fun a =>
        if a ≤ u then p.coeff a * q.coeff (u - a) * r.coeff (i - u) else 0)) := by
    apply finSum_congr
    intro u hu
    rw [finSum_mul_right]
    rw [← finSum_extend (m := u + 1) (n := i + 1) (by omega)
      (f := fun a => if a ≤ u then p.coeff a * q.coeff (u - a) * r.coeff (i - u) else 0)
      (fun a ha _ => if_neg (by omega))]
    apply finSum_congr
    intro a ha
    rw [if_pos (by omega)]
  rw [lhs_eq, finSum_swap]
  apply finSum_congr
  intro a ha
  rw [finSum_mul_left]
  have h1 : finSum (i + 1) (fun u => if a ≤ u then p.coeff a * q.coeff (u - a) * r.coeff (i - u) else 0) =
      finSum (i - a + 1) (fun b => p.coeff a * (q.coeff b * r.coeff (i - a - b))) := by
    have hlen : i + 1 = (i - a + 1) + a := by omega
    rw [hlen, finSum_shift_left (i - a + 1) a
      (fun u => if a ≤ u then p.coeff a * q.coeff (u - a) * r.coeff (i - u) else 0)
      (fun u hu => if_neg (by omega))]
    apply finSum_congr
    intro b _
    rw [if_pos (by omega)]
    have hs1 : b + a - a = b := by omega
    have hs2 : i - (b + a) = i - a - b := by omega
    rw [hs1, hs2, mul_assoc]
  exact h1

private instance : Zero UniPoly := ⟨uniZero⟩
private instance : Add UniPoly := ⟨uniAdd⟩
private instance : Neg UniPoly := ⟨uniNeg⟩

private instance instCommRingUniPoly : CommRing UniPoly where
  add := uniAdd
  add_assoc p q r := uniPoly_ext fun i => add_assoc (p.coeff i) (q.coeff i) (r.coeff i)
  zero := uniZero
  zero_add p := uniPoly_ext fun i => zero_add (p.coeff i)
  add_zero p := uniPoly_ext fun i => add_zero (p.coeff i)
  nsmul := nsmulRec
  add_comm p q := uniPoly_ext fun i => add_comm (p.coeff i) (q.coeff i)
  neg := uniNeg
  zsmul := zsmulRec
  neg_add_cancel p := uniPoly_ext fun i => neg_add_cancel (p.coeff i)
  mul := uniMul
  left_distrib p q r := by
    apply uniPoly_ext; intro i
    change finSum (i + 1) (fun a => p.coeff a * (q.coeff (i - a) + r.coeff (i - a))) =
      finSum (i + 1) (fun a => p.coeff a * q.coeff (i - a)) +
      finSum (i + 1) (fun a => p.coeff a * r.coeff (i - a))
    rw [← finSum_add]
    apply finSum_congr; intro a _; exact mul_add _ _ _
  right_distrib p q r := by
    apply uniPoly_ext; intro i
    change finSum (i + 1) (fun a => (p.coeff a + q.coeff a) * r.coeff (i - a)) =
      finSum (i + 1) (fun a => p.coeff a * r.coeff (i - a)) +
      finSum (i + 1) (fun a => q.coeff a * r.coeff (i - a))
    rw [← finSum_add]
    apply finSum_congr; intro a _; exact add_mul _ _ _
  zero_mul p := by
    apply uniPoly_ext; intro i
    change finSum (i + 1) (fun a => (0 : Int) * p.coeff (i - a)) = 0
    exact finSum_eq_zero (fun _ _ => zero_mul _)
  mul_zero p := by
    apply uniPoly_ext; intro i
    change finSum (i + 1) (fun a => p.coeff a * (0 : Int)) = 0
    exact finSum_eq_zero (fun _ _ => mul_zero _)
  mul_assoc := uniMul_assoc
  one := uniOne
  one_mul p := by
    apply uniPoly_ext; intro i
    change finSum (i + 1) (fun a => (if a = 0 then (1 : Int) else 0) * p.coeff (i - a)) = p.coeff i
    rw [finSum_single (j := 0) (by omega) (fun a _ hne => by rw [if_neg hne, zero_mul])]
    simp
  mul_one p := by
    change uniMul p uniOne = p
    rw [uniMul_comm]
    apply uniPoly_ext; intro i
    change finSum (i + 1) (fun a => (if a = 0 then (1 : Int) else 0) * p.coeff (i - a)) = p.coeff i
    rw [finSum_single (j := 0) (by omega) (fun a _ hne => by rw [if_neg hne, zero_mul])]
    simp
  mul_comm := uniMul_comm

private def uniMono (d : Nat) (c : Int) : UniPoly :=
  ⟨fun i => if i = d then c else 0, ⟨d + 1, fun i hi => if_neg (by omega)⟩⟩

private def uniX : UniPoly := uniMono 1 1

private theorem uniPoly_finSum_coeff (n : Nat) (f : Nat → UniPoly) (i : Nat) :
    (finSum n f).coeff i = finSum n (fun k => (f k).coeff i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    change (finSum k f).coeff i + (f k).coeff i = finSum k (fun j => (f j).coeff i) + (f k).coeff i
    rw [ih]

private def uniGraded : NatGradedRing UniPoly where
  comp d p := uniMono d (p.coeff d)
  exists_degBound p := by
    obtain ⟨N, hN⟩ := p.bound
    refine ⟨N, ?_, ?_⟩
    · intro d hd
      apply uniPoly_ext; intro i
      change (if i = d then p.coeff d else 0) = 0
      split
      · exact hN d hd
      · rfl
    · apply uniPoly_ext; intro i
      rw [uniPoly_finSum_coeff]
      by_cases hi : i < N
      · change finSum N (fun k => if i = k then p.coeff k else 0) = p.coeff i
        rw [finSum_single (j := i) hi (fun k _ hne => if_neg (Ne.symm hne))]
        simp
      · rw [finSum_eq_zero (fun k hk => by
          change (if i = k then p.coeff k else 0) = 0
          rw [if_neg (by omega)])]
        exact (hN i (by omega)).symm
  comp_zero d := uniPoly_ext fun i => by
    change (if i = d then (0 : Int) else 0) = 0
    split <;> rfl
  comp_one d := uniPoly_ext fun i => by
    by_cases hd : d = 0
    · subst hd
      change (if i = 0 then (if (0 : Nat) = 0 then (1 : Int) else 0) else 0) =
        (if (0 : Nat) = 0 then uniOne else 0).coeff i
      simp [uniOne]
    · rw [if_neg hd]
      change (if i = d then (if d = 0 then (1 : Int) else 0) else 0) = 0
      rw [if_neg hd]; split <;> rfl
  comp_add d p q := uniPoly_ext fun i => by
    change (if i = d then p.coeff d + q.coeff d else 0) =
      (if i = d then p.coeff d else 0) + (if i = d then q.coeff d else 0)
    split <;> simp
  comp_neg d p := uniPoly_ext fun i => by
    change (if i = d then -p.coeff d else 0) = -(if i = d then p.coeff d else 0)
    split <;> simp
  comp_mul d p q := uniPoly_ext fun i => by
    rw [uniPoly_finSum_coeff]
    by_cases hid : i = d
    · subst hid
      change (if i = i then finSum (i + 1) (fun a => p.coeff a * q.coeff (i - a)) else 0) =
        finSum (i + 1) (fun k => finSum (i + 1) (fun a =>
          (if a = k then p.coeff k else 0) * (if i - a = i - k then q.coeff (i - k) else 0)))
      rw [if_pos rfl]
      apply finSum_congr
      intro k hk
      symm
      rw [finSum_single (j := k) hk (fun a _ hne => by rw [if_neg hne, zero_mul])]
      simp
    · change (if i = d then _ else 0) =
        finSum (d + 1) (fun k => finSum (i + 1) (fun a =>
          (if a = k then p.coeff k else 0) * (if i - a = d - k then q.coeff (d - k) else 0)))
      rw [if_neg hid]
      symm
      apply finSum_eq_zero
      intro k hk
      apply finSum_eq_zero
      intro a ha
      by_cases hak : a = k
      · subst hak
        have hne : i - a ≠ d - a := by omega
        rw [if_neg hne, mul_zero]
      · rw [if_neg hak, zero_mul]
  comp_comp d e p := uniPoly_ext fun i => by
    by_cases hde : d = e
    · subst hde; simp [uniMono]
    · rw [if_neg hde]
      change (if i = d then (if d = e then p.coeff e else 0) else 0) = 0
      rw [if_neg hde]; split <;> rfl

private theorem uniMono_mul (d₁ d₂ : Nat) (c₁ c₂ : Int) :
    uniMono d₁ c₁ * uniMono d₂ c₂ = uniMono (d₁ + d₂) (c₁ * c₂) := by
  apply uniPoly_ext; intro i
  change finSum (i + 1) (fun a => (if a = d₁ then c₁ else 0) * (if i - a = d₂ then c₂ else 0)) =
    if i = d₁ + d₂ then c₁ * c₂ else 0
  by_cases hi : i = d₁ + d₂
  · subst hi
    rw [if_pos rfl, finSum_single (j := d₁) (by omega) (fun a _ hne => by rw [if_neg hne, zero_mul])]
    simp
  · rw [if_neg hi]
    apply finSum_eq_zero
    intro a ha
    by_cases ha1 : a = d₁
    · subst ha1
      rw [if_pos rfl, if_neg (by omega), mul_zero]
    · rw [if_neg ha1, zero_mul]

private theorem uniGenInDegOne : GenInDegOne uniGraded := by
  have hmono : ∀ (d : Nat) (c : Int), InDegOneSubalg uniGraded (uniMono d c) := by
    intro d
    induction d with
    | zero =>
      intro c
      exact InDegOneSubalg.deg0 (uniPoly_ext fun i => by simp [uniGraded, uniMono])
    | succ k ih =>
      intro c
      have heq : uniMono (k + 1) c = uniMono k c * uniX := by
        rw [uniX, uniMono_mul, mul_one]
      rw [heq]
      exact InDegOneSubalg.mul (ih c)
        (InDegOneSubalg.deg1 (uniPoly_ext fun i => by simp [uniGraded, uniX, uniMono]))
  intro p
  obtain ⟨N, hN, hsum⟩ := uniGraded.exists_degBound p
  rw [← hsum]
  clear hN hsum
  induction N with
  | zero =>
    exact InDegOneSubalg.deg0 (isHomog_zero uniGraded 0)
  | succ k ih =>
    simp only [finSum]
    exact InDegOneSubalg.add ih (hmono k (p.coeff k))

private theorem exists_min_nonzero {f : Nat → Int} {k : Nat} (hk : f k ≠ 0) :
    ∃ m : Nat, f m ≠ 0 ∧ ∀ j, j < m → f j = 0 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ f j ≠ 0
    · obtain ⟨j, hjn, hfj⟩ := h
      exact ih j hjn hfj
    · refine ⟨n, hk, fun j hjn => ?_⟩
      apply Classical.byContradiction
      intro hfj
      exact h ⟨j, hjn, hfj⟩

private theorem uniPoly_domain {p q : UniPoly} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  apply Classical.byContradiction
  intro hnot
  have hp : ∃ i, p.coeff i ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hnot; left
    apply uniPoly_ext; intro i
    apply Classical.byContradiction
    intro hne; exact hall ⟨i, hne⟩
  have hq : ∃ j, q.coeff j ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hnot; right
    apply uniPoly_ext; intro j
    apply Classical.byContradiction
    intro hne; exact hall ⟨j, hne⟩
  obtain ⟨i₀, hi₀⟩ := hp
  obtain ⟨j₀, hj₀⟩ := hq
  obtain ⟨m, hm, hm_min⟩ := exists_min_nonzero hi₀
  obtain ⟨n, hn, hn_min⟩ := exists_min_nonzero hj₀
  have hc : (p * q).coeff (m + n) = 0 := by rw [h]; rfl
  change finSum (m + n + 1) (fun a => p.coeff a * q.coeff (m + n - a)) = 0 at hc
  rw [finSum_single (j := m) (by omega) (fun a _ hne => by
    by_cases ham : a < m
    · rw [hm_min a ham, zero_mul]
    · rw [hn_min (m + n - a) (by omega), mul_zero])] at hc
  rw [Nat.add_sub_cancel_left] at hc
  exact Int.mul_ne_zero hm hn hc

/-! ## Section 6: Concrete Bivariate Polynomial Ring `BiPoly` (`Z[x, y]`) -/

private structure BiPoly where
  coeff : Nat → Nat → Int
  bound : ∃ N : Nat, ∀ i j, N ≤ i + j → coeff i j = 0

private theorem biPoly_ext {p q : BiPoly} (h : ∀ i j, p.coeff i j = q.coeff i j) : p = q := by
  cases p; cases q
  congr
  funext i j
  exact h i j

private def biZero : BiPoly := ⟨fun _ _ => 0, ⟨0, fun _ _ _ => rfl⟩⟩

private def biOne : BiPoly :=
  ⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0, ⟨1, fun i j hij => if_neg (by omega)⟩⟩

private def biAdd (p q : BiPoly) : BiPoly :=
  ⟨fun i j => p.coeff i j + q.coeff i j, by
    obtain ⟨Np, hp⟩ := p.bound
    obtain ⟨Nq, hq⟩ := q.bound
    refine ⟨max Np Nq, fun i j hij => ?_⟩
    rw [hp i j (Nat.le_trans (Nat.le_max_left _ _) hij),
      hq i j (Nat.le_trans (Nat.le_max_right _ _) hij), add_zero]⟩

private def biNeg (p : BiPoly) : BiPoly :=
  ⟨fun i j => -p.coeff i j, by
    obtain ⟨Np, hp⟩ := p.bound
    exact ⟨Np, fun i j hij => by rw [hp i j hij]; rfl⟩⟩

private def biMul (p q : BiPoly) : BiPoly :=
  ⟨fun i j =>
    finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))), by
    obtain ⟨Np, hp⟩ := p.bound
    obtain ⟨Nq, hq⟩ := q.bound
    refine ⟨Np + Nq, fun i j hij => ?_⟩
    apply finSum_eq_zero; intro a _
    apply finSum_eq_zero; intro b _
    by_cases hab : Np ≤ a + b
    · rw [hp a b hab, zero_mul]
    · rw [hq (i - a) (j - b) (by omega), mul_zero]⟩

private theorem biMul_comm (p q : BiPoly) : biMul p q = biMul q p := by
  apply biPoly_ext; intro i j
  change finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))) =
    finSum (i + 1) (fun a => finSum (j + 1) (fun b => q.coeff a b * p.coeff (i - a) (j - b)))
  rw [← finSum_reverse i (fun a => finSum (j + 1) (fun b => q.coeff a b * p.coeff (i - a) (j - b)))]
  apply finSum_congr; intro a ha
  rw [← finSum_reverse j (fun b => q.coeff (i - a) b * p.coeff (i - (i - a)) (j - b))]
  apply finSum_congr; intro b hb
  have h1 : i - (i - a) = a := by omega
  have h2 : j - (j - b) = b := by omega
  rw [h1, h2, mul_comm]

private theorem biMul_assoc (p q r : BiPoly) :
    biMul (biMul p q) r = biMul p (biMul q r) := by
  apply biPoly_ext; intro i j
  change finSum (i + 1) (fun u => finSum (j + 1) (fun v =>
      finSum (u + 1) (fun a => finSum (v + 1) (fun b => p.coeff a b * q.coeff (u - a) (v - b))) *
        r.coeff (i - u) (j - v))) =
    finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
      p.coeff a b * finSum (i - a + 1) (fun c => finSum (j - b + 1) (fun d =>
        q.coeff c d * r.coeff (i - a - c) (j - b - d)))))
  have lhs1 : ∀ u v, u ≤ i → v ≤ j →
      finSum (u + 1) (fun a => finSum (v + 1) (fun b => p.coeff a b * q.coeff (u - a) (v - b))) *
        r.coeff (i - u) (j - v) =
      finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
        if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0)) := by
    intro u v hu hv
    rw [finSum_mul_right]
    rw [← finSum_extend (m := u + 1) (n := i + 1) (by omega)
      (f := fun a => finSum (j + 1) (fun b =>
        if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0))
      (fun a ha _ => finSum_eq_zero (fun b _ => if_neg (by omega)))]
    apply finSum_congr; intro a ha
    rw [finSum_mul_right]
    rw [← finSum_extend (m := v + 1) (n := j + 1) (by omega)
      (f := fun b =>
        if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0)
      (fun b hb _ => if_neg (by omega))]
    apply finSum_congr; intro b hb
    rw [if_pos (by omega)]
  have step1 :
      finSum (i + 1) (fun u => finSum (j + 1) (fun v =>
        finSum (u + 1) (fun a => finSum (v + 1) (fun b => p.coeff a b * q.coeff (u - a) (v - b))) *
          r.coeff (i - u) (j - v))) =
      finSum (i + 1) (fun u => finSum (j + 1) (fun v =>
        finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
          if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0)))) :=
    finSum_congr (fun u hu => finSum_congr (fun v hv => lhs1 u v (by omega) (by omega)))
  rw [step1]
  have swap1 :
      finSum (i + 1) (fun u => finSum (j + 1) (fun v =>
        finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
          if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0)))) =
      finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
        finSum (i + 1) (fun u => finSum (j + 1) (fun v =>
          if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0)))) := by
    trans (finSum (i + 1) (fun u => finSum (i + 1) (fun a => finSum (j + 1) (fun v => finSum (j + 1) (fun b =>
      if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0)))))
    · apply finSum_congr; intro u _; exact finSum_swap (j + 1) (i + 1) _
    · rw [finSum_swap (i + 1) (i + 1)]
      apply finSum_congr; intro a _
      trans (finSum (i + 1) (fun u => finSum (j + 1) (fun b => finSum (j + 1) (fun v =>
        if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0))))
      · apply finSum_congr; intro u _; exact finSum_swap (j + 1) (j + 1) _
      · exact finSum_swap (i + 1) (j + 1) _
  rw [swap1]
  apply finSum_congr; intro a ha
  apply finSum_congr; intro b hb
  rw [finSum_mul_left]
  have hleni : i + 1 = (i - a + 1) + a := by omega
  rw [hleni, finSum_shift_left (i - a + 1) a
    (fun u => finSum (j + 1) (fun v =>
      if a ≤ u ∧ b ≤ v then p.coeff a b * q.coeff (u - a) (v - b) * r.coeff (i - u) (j - v) else 0))
    (fun u hu => finSum_eq_zero (fun v _ => if_neg (by omega)))]
  apply finSum_congr; intro c _
  rw [finSum_mul_left]
  have hlenj : j + 1 = (j - b + 1) + b := by omega
  rw [hlenj, finSum_shift_left (j - b + 1) b
    (fun v =>
      if a ≤ c + a ∧ b ≤ v then p.coeff a b * q.coeff (c + a - a) (v - b) * r.coeff (i - (c + a)) (j - v) else 0)
    (fun v hv => if_neg (by omega))]
  apply finSum_congr; intro d _
  rw [if_pos (by omega)]
  have hs1 : c + a - a = c := by omega
  have hs2 : d + b - b = d := by omega
  have hs3 : i - (c + a) = i - a - c := by omega
  have hs4 : j - (d + b) = j - b - d := by omega
  rw [hs1, hs2, hs3, hs4, mul_assoc]

private instance : Zero BiPoly := ⟨biZero⟩
private instance : Add BiPoly := ⟨biAdd⟩
private instance : Neg BiPoly := ⟨biNeg⟩

private instance instCommRingBiPoly : CommRing BiPoly where
  add := biAdd
  add_assoc p q r := biPoly_ext fun i j => add_assoc (p.coeff i j) (q.coeff i j) (r.coeff i j)
  zero := biZero
  zero_add p := biPoly_ext fun i j => zero_add (p.coeff i j)
  add_zero p := biPoly_ext fun i j => add_zero (p.coeff i j)
  nsmul := nsmulRec
  add_comm p q := biPoly_ext fun i j => add_comm (p.coeff i j) (q.coeff i j)
  neg := biNeg
  zsmul := zsmulRec
  neg_add_cancel p := biPoly_ext fun i j => neg_add_cancel (p.coeff i j)
  mul := biMul
  left_distrib p q r := by
    apply biPoly_ext; intro i j
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * (q.coeff (i - a) (j - b) + r.coeff (i - a) (j - b)))) =
      finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))) +
      finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * r.coeff (i - a) (j - b)))
    rw [← finSum_add]
    apply finSum_congr; intro a _
    rw [← finSum_add]
    apply finSum_congr; intro b _; exact mul_add _ _ _
  right_distrib p q r := by
    apply biPoly_ext; intro i j
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b => (p.coeff a b + q.coeff a b) * r.coeff (i - a) (j - b))) =
      finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * r.coeff (i - a) (j - b))) +
      finSum (i + 1) (fun a => finSum (j + 1) (fun b => q.coeff a b * r.coeff (i - a) (j - b)))
    rw [← finSum_add]
    apply finSum_congr; intro a _
    rw [← finSum_add]
    apply finSum_congr; intro b _; exact add_mul _ _ _
  zero_mul p := by
    apply biPoly_ext; intro i j
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b => (0 : Int) * p.coeff (i - a) (j - b))) = 0
    exact finSum_eq_zero (fun _ _ => finSum_eq_zero (fun _ _ => zero_mul _))
  mul_zero p := by
    apply biPoly_ext; intro i j
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * (0 : Int))) = 0
    exact finSum_eq_zero (fun _ _ => finSum_eq_zero (fun _ _ => mul_zero _))
  mul_assoc := biMul_assoc
  one := biOne
  one_mul p := by
    apply biPoly_ext; intro i j
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
      (if a = 0 ∧ b = 0 then (1 : Int) else 0) * p.coeff (i - a) (j - b))) = p.coeff i j
    rw [finSum_single (j := 0) (by omega) (fun a _ hne =>
      finSum_eq_zero (fun b _ => by rw [if_neg (by omega), zero_mul]))]
    rw [finSum_single (j := 0) (by omega) (fun b _ hne => by rw [if_neg (by omega), zero_mul])]
    simp
  mul_one p := by
    change biMul p biOne = p
    rw [biMul_comm]
    apply biPoly_ext; intro i j
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
      (if a = 0 ∧ b = 0 then (1 : Int) else 0) * p.coeff (i - a) (j - b))) = p.coeff i j
    rw [finSum_single (j := 0) (by omega) (fun a _ hne =>
      finSum_eq_zero (fun b _ => by rw [if_neg (by omega), zero_mul]))]
    rw [finSum_single (j := 0) (by omega) (fun b _ hne => by rw [if_neg (by omega), zero_mul])]
    simp
  mul_comm := biMul_comm

private theorem biPoly_finSum_coeff (n : Nat) (f : Nat → BiPoly) (i j : Nat) :
    (finSum n f).coeff i j = finSum n (fun k => (f k).coeff i j) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    change (finSum k f).coeff i j + (f k).coeff i j = finSum k (fun m => (f m).coeff i j) + (f k).coeff i j
    rw [ih]

private def biMono (a b : Nat) (c : Int) : BiPoly :=
  ⟨fun i j => if i = a ∧ j = b then c else 0, ⟨a + b + 1, fun i j hij => if_neg (by omega)⟩⟩

private def biX : BiPoly := biMono 1 0 1
private def biY : BiPoly := biMono 0 1 1

private theorem biMono_mul (a₁ b₁ a₂ b₂ : Nat) (c₁ c₂ : Int) :
    biMono a₁ b₁ c₁ * biMono a₂ b₂ c₂ = biMono (a₁ + a₂) (b₁ + b₂) (c₁ * c₂) := by
  apply biPoly_ext; intro i j
  change finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
    (if a = a₁ ∧ b = b₁ then c₁ else 0) * (if i - a = a₂ ∧ j - b = b₂ then c₂ else 0))) =
    if i = a₁ + a₂ ∧ j = b₁ + b₂ then c₁ * c₂ else 0
  by_cases hij : i = a₁ + a₂ ∧ j = b₁ + b₂
  · rcases hij with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    rw [finSum_single (j := a₁) (by omega) (fun a _ hne =>
      finSum_eq_zero (fun b _ => by rw [if_neg (by omega), zero_mul]))]
    rw [finSum_single (j := b₁) (by omega) (fun b _ hne => by rw [if_neg (by omega), zero_mul])]
    simp
  · rw [if_neg hij]
    apply finSum_eq_zero; intro a ha
    apply finSum_eq_zero; intro b hb
    by_cases hab : a = a₁ ∧ b = b₁
    · rcases hab with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega), mul_zero]
    · rw [if_neg hab, zero_mul]

private theorem biX_pow (k : Nat) : biX ^ k = biMono k 0 1 := by
  induction k with
  | zero =>
    apply biPoly_ext; intro i j; rfl
  | succ m ih =>
    rw [pow_succ, ih, biX, biMono_mul, mul_one]

private theorem biX_pow_mul_coeff (k : Nat) (p : BiPoly) (i j : Nat) :
    (biX ^ k * p).coeff i j = if k ≤ i then p.coeff (i - k) j else 0 := by
  rw [biX_pow]
  change finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
    (if a = k ∧ b = 0 then (1 : Int) else 0) * p.coeff (i - a) (j - b))) = _
  by_cases hki : k ≤ i
  · rw [if_pos hki]
    rw [finSum_single (j := k) (by omega) (fun a _ hne =>
      finSum_eq_zero (fun b _ => by rw [if_neg (by omega), zero_mul]))]
    rw [finSum_single (j := 0) (by omega) (fun b _ hne => by rw [if_neg (by omega), zero_mul])]
    simp
  · rw [if_neg hki]
    apply finSum_eq_zero; intro a ha
    apply finSum_eq_zero; intro b _
    rw [if_neg (by omega), zero_mul]

/-- General weighted grading on `BiPoly` with weights `deg x = 1, deg y = w` (`w >= 1`). -/
private def biWeightedGraded (w : Nat) (hw : 1 ≤ w) : NatGradedRing BiPoly where
  comp d p :=
    ⟨fun i j => if i + w * j = d then p.coeff i j else 0, by
      obtain ⟨N, hN⟩ := p.bound
      exact ⟨N, fun i j hij => by split; exact hN i j hij; rfl⟩⟩
  exists_degBound p := by
    obtain ⟨N, hN⟩ := p.bound
    refine ⟨w * N, ?_, ?_⟩
    · intro d hd
      apply biPoly_ext; intro i j
      change (if i + w * j = d then p.coeff i j else 0) = 0
      split
      · rename_i heq
        have hij : N ≤ i + j := by
          have : i + w * j ≤ w * (i + j) := by
            rw [Nat.mul_add]
            have : i ≤ w * i := by
              calc i = 1 * i := (Nat.one_mul i).symm
                _ ≤ w * i := Nat.mul_le_mul_right i hw
            omega
          have h1 : w * N ≤ w * (i + j) := by omega
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        exact hN i j hij
      · rfl
    · apply biPoly_ext; intro i j
      rw [biPoly_finSum_coeff]
      by_cases hij : i + j < N
      · have hlt : i + w * j < w * N := by
          have : i + w * j ≤ w * (i + j) := by
            rw [Nat.mul_add]
            have : i ≤ w * i := by
              calc i = 1 * i := (Nat.one_mul i).symm
                _ ≤ w * i := Nat.mul_le_mul_right i hw
            omega
          have h1 : w * (i + j) < w * N := Nat.mul_lt_mul_of_pos_left hij (by omega)
          omega
        rw [finSum_single (j := i + w * j) hlt (fun k _ hne => if_neg (Ne.symm hne))]
        simp
      · rw [finSum_eq_zero (fun k _ => by
          change (if i + w * j = k then p.coeff i j else 0) = 0
          split
          · exact hN i j (by omega)
          · rfl)]
        exact (hN i j (by omega)).symm
  comp_zero d := biPoly_ext fun i j => by
    change (if i + w * j = d then (0 : Int) else 0) = 0
    split <;> rfl
  comp_one d := biPoly_ext fun i j => by
    by_cases hd : d = 0
    · subst hd
      change (if i + w * j = 0 then (if i = 0 ∧ j = 0 then (1 : Int) else 0) else 0) =
        (if (0 : Nat) = 0 then biOne else 0).coeff i j
      simp only [ite_true, biOne]
      by_cases hij : i = 0 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩; simp
      · have hne : i + w * j ≠ 0 := by
          intro h0
          have hi : i = 0 := by omega
          have hj : w * j = 0 := by omega
          have hj0 : j = 0 := by
            rcases Nat.mul_eq_zero.1 hj with h | h
            · omega
            · exact h
          exact hij ⟨hi, hj0⟩
        rw [if_neg hne, if_neg hij]
    · rw [if_neg hd]
      change (if i + w * j = d then (if i = 0 ∧ j = 0 then (1 : Int) else 0) else 0) = 0
      split
      · rename_i heq
        rw [if_neg (by rintro ⟨rfl, rfl⟩; simp at heq; exact hd heq.symm)]
      · rfl
  comp_add d p q := biPoly_ext fun i j => by
    change (if i + w * j = d then p.coeff i j + q.coeff i j else 0) =
      (if i + w * j = d then p.coeff i j else 0) + (if i + w * j = d then q.coeff i j else 0)
    split <;> simp
  comp_neg d p := biPoly_ext fun i j => by
    change (if i + w * j = d then -p.coeff i j else 0) = -(if i + w * j = d then p.coeff i j else 0)
    split <;> simp
  comp_mul d p q := biPoly_ext fun i j => by
    rw [biPoly_finSum_coeff]
    by_cases hdeg : i + w * j = d
    · change (if i + w * j = d then
        finSum (i + 1) (fun a => finSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))) else 0) =
        finSum (d + 1) (fun k => finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
          (if a + w * b = k then p.coeff a b else 0) *
          (if (i - a) + w * (j - b) = d - k then q.coeff (i - a) (j - b) else 0))))
      rw [if_pos hdeg]
      symm
      rw [finSum_swap (d + 1) (i + 1)]
      apply finSum_congr; intro a ha
      rw [finSum_swap (d + 1) (j + 1)]
      apply finSum_congr; intro b hb
      have hle : a + w * b ≤ d := by
        have : w * b ≤ w * j := Nat.mul_le_mul_left w (by omega)
        omega
      rw [finSum_single (j := a + w * b) (by omega) (fun k _ hne => by
        rw [if_neg (Ne.symm hne), zero_mul])]
      have hrem : (i - a) + w * (j - b) = d - (a + w * b) := by
        have h1 : w * (j - b) + w * b = w * j := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      rw [if_pos rfl, if_pos hrem]
    · change (if i + w * j = d then _ else 0) =
        finSum (d + 1) (fun k => finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
          (if a + w * b = k then p.coeff a b else 0) *
          (if (i - a) + w * (j - b) = d - k then q.coeff (i - a) (j - b) else 0))))
      rw [if_neg hdeg]
      symm
      apply finSum_eq_zero; intro k hk
      apply finSum_eq_zero; intro a ha
      apply finSum_eq_zero; intro b hb
      by_cases h1 : a + w * b = k
      · have hne : (i - a) + w * (j - b) ≠ d - k := by
          intro h2
          have h3 : w * (j - b) + w * b = w * j := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        rw [if_neg hne, mul_zero]
      · rw [if_neg h1, zero_mul]
  comp_comp d e p := by
    by_cases hde : d = e
    · subst hde
      rw [if_pos rfl]
      apply biPoly_ext; intro i j
      change (if i + w * j = d then (if i + w * j = d then p.coeff i j else 0) else 0) =
        if i + w * j = d then p.coeff i j else 0
      split <;> simp_all
    · rw [if_neg hde]
      apply biPoly_ext; intro i j
      change (if i + w * j = d then (if i + w * j = e then p.coeff i j else 0) else 0) = 0
      split
      · rename_i heq
        rw [if_neg (by omega)]
      · rfl

private abbrev biStdGraded : NatGradedRing BiPoly := biWeightedGraded 1 (Nat.le_refl 1)
private abbrev biW12Graded : NatGradedRing BiPoly := biWeightedGraded 2 (by omega)

private theorem biStdGenInDegOne : GenInDegOne biStdGraded := by
  have hmono : ∀ (a b : Nat) (c : Int), InDegOneSubalg biStdGraded (biMono a b c) := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro c
        exact InDegOneSubalg.deg0 (biPoly_ext fun i j => by
          change (if i + 1 * j = 0 then (if i = 0 ∧ j = 0 then c else 0) else 0) =
            if i = 0 ∧ j = 0 then c else 0
          by_cases h : i = 0 ∧ j = 0
          · rcases h with ⟨rfl, rfl⟩; simp
          · rw [if_neg h]; split <;> rfl)
      | succ k ih =>
        intro c
        have heq : biMono 0 (k + 1) c = biMono 0 k c * biY := by
          rw [biY, biMono_mul, mul_one]
        rw [heq]
        exact InDegOneSubalg.mul (ih c)
          (InDegOneSubalg.deg1 (biPoly_ext fun i j => by
            change (if i + 1 * j = 1 then (if i = 0 ∧ j = 1 then (1 : Int) else 0) else 0) =
              if i = 0 ∧ j = 1 then 1 else 0
            by_cases h : i = 0 ∧ j = 1
            · rcases h with ⟨rfl, rfl⟩; simp
            · rw [if_neg h]; split <;> rfl))
    | succ k ih =>
      intro b c
      have heq : biMono (k + 1) b c = biMono k b c * biX := by
        rw [biX, biMono_mul, mul_one]; simp
      rw [heq]
      exact InDegOneSubalg.mul (ih b c)
        (InDegOneSubalg.deg1 (biPoly_ext fun i j => by
          change (if i + 1 * j = 1 then (if i = 1 ∧ j = 0 then (1 : Int) else 0) else 0) =
            if i = 1 ∧ j = 0 then 1 else 0
          by_cases h : i = 1 ∧ j = 0
          · rcases h with ⟨rfl, rfl⟩; simp
          · rw [if_neg h]; split <;> rfl))
  intro p
  obtain ⟨N, hN⟩ := p.bound
  have hsum : p = finSum N (fun a => finSum N (fun b => biMono a b (p.coeff a b))) := by
    apply biPoly_ext; intro i j
    rw [biPoly_finSum_coeff]
    by_cases hij : i + j < N
    · rw [finSum_single (j := i) (by omega) (fun a _ hne => by
        rw [biPoly_finSum_coeff]
        exact finSum_eq_zero (fun b _ => by
          change (if i = a ∧ j = b then p.coeff a b else 0) = 0
          rw [if_neg (by omega)]))]
      rw [biPoly_finSum_coeff]
      rw [finSum_single (j := j) (by omega) (fun b _ hne => by
        change (if i = i ∧ j = b then p.coeff i b else 0) = 0
        rw [if_neg (by omega)])]
      simp [biMono]
    · rw [hN i j (by omega)]
      symm
      apply finSum_eq_zero; intro a ha
      rw [biPoly_finSum_coeff]
      apply finSum_eq_zero; intro b hb
      change (if i = a ∧ j = b then p.coeff a b else 0) = 0
      split
      · rename_i heq
        rcases heq with ⟨rfl, rfl⟩
        exact hN i j (by omega)
      · rfl
  rw [hsum]
  have houter : ∀ m, InDegOneSubalg biStdGraded
      (finSum m (fun a => finSum N (fun b => biMono a b (p.coeff a b)))) := by
    intro m
    induction m with
    | zero => exact InDegOneSubalg.deg0 (isHomog_zero biStdGraded 0)
    | succ k ih =>
      simp only [finSum]
      refine InDegOneSubalg.add ih ?_
      have hinner : ∀ r, InDegOneSubalg biStdGraded
          (finSum r (fun b => biMono k b (p.coeff k b))) := by
        intro r
        induction r with
        | zero => exact InDegOneSubalg.deg0 (isHomog_zero biStdGraded 0)
        | succ s ihs =>
          simp only [finSum]
          exact InDegOneSubalg.add ihs (hmono k s (p.coeff k s))
      exact hinner N
  exact houter N

/-! ## Section 7: Part 4 — Weighted `P(1, 2)` Witness -/

private def phiW12 : GradedRingHom uniGraded biW12Graded where
  toFun p := ⟨fun i j => if j = 0 then p.coeff i else 0, by
    obtain ⟨N, hN⟩ := p.bound
    refine ⟨N, fun i j hij => ?_⟩
    split
    · rename_i hj; subst hj; exact hN i (by omega)
    · rfl⟩
  map_zero := biPoly_ext fun i j => by
    change (if j = 0 then (0 : Int) else 0) = 0; split <;> rfl
  map_one := biPoly_ext fun i j => by
    change (if j = 0 then (if i = 0 then (1 : Int) else 0) else 0) =
      if i = 0 ∧ j = 0 then 1 else 0
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]; split <;> simp_all
  map_add p q := biPoly_ext fun i j => by
    change (if j = 0 then p.coeff i + q.coeff i else 0) =
      (if j = 0 then p.coeff i else 0) + (if j = 0 then q.coeff i else 0)
    split <;> simp
  map_mul p q := biPoly_ext fun i j => by
    by_cases hj : j = 0
    · subst hj
      change finSum (i + 1) (fun a => p.coeff a * q.coeff (i - a)) =
        finSum (i + 1) (fun a => finSum 1 (fun b =>
          (if b = 0 then p.coeff a else 0) * (if 0 - b = 0 then q.coeff (i - a) else 0)))
      apply finSum_congr; intro a _
      simp [finSum]
    · change (if j = 0 then _ else 0) =
        finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
          (if b = 0 then p.coeff a else 0) * (if j - b = 0 then q.coeff (i - a) else 0)))
      rw [if_neg hj]
      symm
      apply finSum_eq_zero; intro a _
      apply finSum_eq_zero; intro b _
      by_cases hb : b = 0
      · subst hb; rw [if_pos rfl, if_neg (by omega), mul_zero]
      · rw [if_neg hb, zero_mul]
  map_comp d p := biPoly_ext fun i j => by
    change (if i + 2 * j = d then (if j = 0 then p.coeff i else 0) else 0) =
      if j = 0 then (if i = d then p.coeff d else 0) else 0
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.mul_zero, Nat.add_zero, ite_true]
      by_cases hid : i = d
      · subst hid; simp
      · simp [hid]
    · simp [hj]

private def evalXZero (p : BiPoly) : UniPoly :=
  ⟨fun j => p.coeff 0 j, by
    obtain ⟨N, hN⟩ := p.bound
    exact ⟨N, fun j hj => hN 0 j (by omega)⟩⟩

private theorem evalXZero_mul (p q : BiPoly) :
    evalXZero (p * q) = evalXZero p * evalXZero q := by
  apply uniPoly_ext; intro j
  change finSum 1 (fun a => finSum (j + 1) (fun b => p.coeff a b * q.coeff (0 - a) (j - b))) =
    finSum (j + 1) (fun b => p.coeff 0 b * q.coeff 0 (j - b))
  simp [finSum]

private def primeX : HomogPrime biW12Graded where
  mem p := evalXZero p = 0
  zero_mem := uniPoly_ext fun _ => rfl
  add_mem {p q} hp hq := by
    apply uniPoly_ext; intro j
    have h1 : p.coeff 0 j = 0 := congrArg (fun u => u.coeff j) hp
    have h2 : q.coeff 0 j = 0 := congrArg (fun u => u.coeff j) hq
    change p.coeff 0 j + q.coeff 0 j = 0
    rw [h1, h2, add_zero]
  neg_mem {p} hp := by
    apply uniPoly_ext; intro j
    have h1 : p.coeff 0 j = 0 := congrArg (fun u => u.coeff j) hp
    change -p.coeff 0 j = 0
    rw [h1]; rfl
  mul_mem_left r {p} hp := by
    rw [evalXZero_mul, hp, mul_zero]
  one_not_mem h := by
    have h0 : (evalXZero biOne).coeff 0 = 0 := congrArg (fun u => u.coeff 0) h
    change (1 : Int) = 0 at h0
    omega
  prime {p q} h := by
    change evalXZero (p * q) = 0 at h
    rw [evalXZero_mul] at h
    exact uniPoly_domain h
  homog {p} hp d := by
    apply uniPoly_ext; intro j
    have h1 : p.coeff 0 j = 0 := congrArg (fun u => u.coeff j) hp
    change (if 0 + 2 * j = d then p.coeff 0 j else 0) = 0
    rw [h1]; split <;> rfl

private theorem part4_main :
    ∃ (A R : Type) (_ : CommRing A) (_ : CommRing R)
      (GA : NatGradedRing A) (GR : NatGradedRing R)
      (Φ : GradedRingHom GA GR),
      GenInDegOne GA ∧ BijOnDeg Φ 0 ∧ BijOnDeg Φ 1 ∧
      (∃ q : ProjPoint GR, ¬ InProjDom Φ q) ∧
      (∃ s : A, IsHomog GA 1 s ∧ ¬ IsLocSurj Φ 1 s) := by
  refine ⟨UniPoly, BiPoly, instCommRingUniPoly, instCommRingBiPoly,
    uniGraded, biW12Graded, phiW12, uniGenInDegOne, ?_, ?_, ?_, ?_⟩
  · -- BijOnDeg phiW12 0
    constructor
    · intro y hy
      refine ⟨uniMono 0 (y.coeff 0 0), uniPoly_ext fun i => by simp [uniGraded, uniMono], ?_⟩
      rw [← hy]
      apply biPoly_ext; intro i j
      change (if j = 0 then (if i = 0 then y.coeff 0 0 else 0) else 0) =
        if i + 2 * j = 0 then y.coeff i j else 0
      by_cases h : i = 0 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : i + 2 * j ≠ 0 := by omega
        rw [if_neg hne]
        split <;> simp_all
    · intro x₁ x₂ _ _ h
      apply uniPoly_ext; intro i
      have hi := congrArg (fun u => u.coeff i 0) h
      simpa [phiW12] using hi
  · -- BijOnDeg phiW12 1
    constructor
    · intro y hy
      refine ⟨uniMono 1 (y.coeff 1 0), uniPoly_ext fun i => by simp [uniGraded, uniMono], ?_⟩
      rw [← hy]
      apply biPoly_ext; intro i j
      change (if j = 0 then (if i = 1 then y.coeff 1 0 else 0) else 0) =
        if i + 2 * j = 1 then y.coeff i j else 0
      by_cases h : i = 1 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : i + 2 * j ≠ 1 := by omega
        rw [if_neg hne]
        split <;> simp_all
    · intro x₁ x₂ _ _ h
      apply uniPoly_ext; intro i
      have hi := congrArg (fun u => u.coeff i 0) h
      simpa [phiW12] using hi
  · -- Nonempty indeterminacy locus: q = primeX
    have hy_hom : IsHomog biW12Graded 2 biY := by
      apply biPoly_ext; intro i j
      change (if i + 2 * j = 2 then (if i = 0 ∧ j = 1 then (1 : Int) else 0) else 0) =
        if i = 0 ∧ j = 1 then 1 else 0
      by_cases h : i = 0 ∧ j = 1
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [if_neg h]; split <;> rfl
    have hy_not : ¬ primeX.mem biY := by
      intro h
      have h1 : (evalXZero biY).coeff 1 = 0 := congrArg (fun u => u.coeff 1) h
      change (1 : Int) = 0 at h1
      omega
    let q : ProjPoint biW12Graded := ⟨primeX, ⟨2, by omega, biY, hy_hom, hy_not⟩⟩
    refine ⟨q, ?_⟩
    rintro ⟨d, hd, f, hf, hnf⟩
    apply hnf
    apply uniPoly_ext; intro j
    change (if j = 0 then f.coeff 0 else 0) = 0
    split
    · have h0 : f.coeff 0 = (uniGraded.comp d f).coeff 0 := by rw [hf]
      rw [h0]
      change (if (0 : Nat) = d then f.coeff d else 0) = 0
      rw [if_neg (by omega)]
    · rfl
  · -- Not surjective on A_{(x)} -> R_{(x)}
    have hx_hom : IsHomog uniGraded 1 uniX :=
      uniPoly_ext fun i => by simp [uniGraded, uniX, uniMono]
    refine ⟨uniX, hx_hom, ?_⟩
    intro hsurj
    have hy_hom : IsHomog biW12Graded (2 * 1) biY := by
      apply biPoly_ext; intro i j
      change (if i + 2 * j = 2 then (if i = 0 ∧ j = 1 then (1 : Int) else 0) else 0) =
        if i = 0 ∧ j = 1 then 1 else 0
      by_cases h : i = 0 ∧ j = 1
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [if_neg h]; split <;> rfl
    obtain ⟨j, m, a, _, hm⟩ := hsurj 2 biY hy_hom
    have hphiX : phiW12.toFun uniX = biX := by
      apply biPoly_ext; intro i j
      change (if j = 0 then (if i = 1 then (1 : Int) else 0) else 0) =
        if i = 1 ∧ j = 0 then 1 else 0
      by_cases h : i = 1 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [if_neg h]; split <;> simp_all
    rw [hphiX] at hm
    have hcoeff : (biX ^ m * (biX ^ 2 * phiW12.toFun a - biX ^ j * biY)).coeff (m + j) 1 = 0 := by
      rw [hm]; rfl
    rw [biX_pow_mul_coeff, if_pos (by omega)] at hcoeff
    have hsub : (biX ^ 2 * phiW12.toFun a - biX ^ j * biY).coeff j 1 =
        (biX ^ 2 * phiW12.toFun a).coeff j 1 - (biX ^ j * biY).coeff j 1 := by
      rw [sub_eq_add_neg]; rfl
    have hmj : m + j - m = j := by omega
    rw [hmj, hsub, biX_pow_mul_coeff, biX_pow_mul_coeff] at hcoeff
    have hleft : (if 2 ≤ j then (phiW12.toFun a).coeff (j - 2) 1 else 0) = 0 := by
      split
      · change (if (1 : Nat) = 0 then a.coeff (j - 2) else 0) = 0; rfl
      · rfl
    have hright : (if j ≤ j then biY.coeff (j - j) 1 else 0) = 1 := by
      rw [if_pos (Nat.le_refl j), Nat.sub_self]; rfl
    rw [hleft, hright] at hcoeff
    omega

/-! ## Section 8: Part 5 — Hyperelliptic Double Cover `Z[x, y][w]/(w^2 - x^4 - y^4)` -/

private def biH4 : BiPoly := biMono 4 0 1 + biMono 0 4 1

private theorem biH4_homog : IsHomog biStdGraded 4 biH4 := by
  apply isHomog_add biStdGraded
  · apply biPoly_ext; intro i j
    change (if i + 1 * j = 4 then (if i = 4 ∧ j = 0 then (1 : Int) else 0) else 0) =
      if i = 4 ∧ j = 0 then 1 else 0
    by_cases h : i = 4 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]; split <;> rfl
  · apply biPoly_ext; intro i j
    change (if i + 1 * j = 4 then (if i = 0 ∧ j = 4 then (1 : Int) else 0) else 0) =
      if i = 0 ∧ j = 4 then 1 else 0
    by_cases h : i = 0 ∧ j = 4
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]; split <;> rfl

private structure HyperRing where
  p0 : BiPoly
  p1 : BiPoly

private theorem hyperRing_ext {u v : HyperRing} (h0 : u.p0 = v.p0) (h1 : u.p1 = v.p1) : u = v := by
  cases u; cases v; congr

private instance : Zero HyperRing := ⟨⟨0, 0⟩⟩
private instance : Add HyperRing := ⟨fun u v => ⟨u.p0 + v.p0, u.p1 + v.p1⟩⟩
private instance : Neg HyperRing := ⟨fun u => ⟨-u.p0, -u.p1⟩⟩

private instance instCommRingHyperRing : CommRing HyperRing where
  add u v := ⟨u.p0 + v.p0, u.p1 + v.p1⟩
  add_assoc u v w := hyperRing_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add u := hyperRing_ext (zero_add _) (zero_add _)
  add_zero u := hyperRing_ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  add_comm u v := hyperRing_ext (add_comm _ _) (add_comm _ _)
  neg u := ⟨-u.p0, -u.p1⟩
  zsmul := zsmulRec
  neg_add_cancel u := hyperRing_ext (neg_add_cancel _) (neg_add_cancel _)
  mul u v := ⟨u.p0 * v.p0 + u.p1 * v.p1 * biH4, u.p0 * v.p1 + u.p1 * v.p0⟩
  left_distrib u v w := by
    apply hyperRing_ext
    · change u.p0 * (v.p0 + w.p0) + u.p1 * (v.p1 + w.p1) * biH4 =
        (u.p0 * v.p0 + u.p1 * v.p1 * biH4) + (u.p0 * w.p0 + u.p1 * w.p1 * biH4)
      rw [mul_add, mul_add, add_mul, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (u.p0 * w.p0), add_comm (u.p0 * w.p0), add_assoc]
    · change u.p0 * (v.p1 + w.p1) + u.p1 * (v.p0 + w.p0) =
        (u.p0 * v.p1 + u.p1 * v.p0) + (u.p0 * w.p1 + u.p1 * w.p0)
      rw [mul_add, mul_add, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (u.p0 * w.p1), add_comm (u.p0 * w.p1), add_assoc]
  right_distrib u v w := by
    apply hyperRing_ext
    · change (u.p0 + v.p0) * w.p0 + (u.p1 + v.p1) * w.p1 * biH4 =
        (u.p0 * w.p0 + u.p1 * w.p1 * biH4) + (v.p0 * w.p0 + v.p1 * w.p1 * biH4)
      rw [add_mul, add_mul, add_mul, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (v.p0 * w.p0), add_comm (v.p0 * w.p0), add_assoc]
    · change (u.p0 + v.p0) * w.p1 + (u.p1 + v.p1) * w.p0 =
        (u.p0 * w.p1 + u.p1 * w.p0) + (v.p0 * w.p1 + v.p1 * w.p0)
      rw [add_mul, add_mul, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (v.p0 * w.p1), add_comm (v.p0 * w.p1), add_assoc]
  zero_mul u := hyperRing_ext
    (by change (0 : BiPoly) * u.p0 + 0 * u.p1 * biH4 = 0; simp)
    (by change (0 : BiPoly) * u.p1 + 0 * u.p0 = 0; simp)
  mul_zero u := hyperRing_ext
    (by change u.p0 * (0 : BiPoly) + u.p1 * 0 * biH4 = 0; simp)
    (by change u.p0 * (0 : BiPoly) + u.p1 * 0 = 0; simp)
  mul_assoc u v w := by
    apply hyperRing_ext
    · change (u.p0 * v.p0 + u.p1 * v.p1 * biH4) * w.p0 + (u.p0 * v.p1 + u.p1 * v.p0) * w.p1 * biH4 =
        u.p0 * (v.p0 * w.p0 + v.p1 * w.p1 * biH4) + u.p1 * (v.p0 * w.p1 + v.p1 * w.p0) * biH4
      rw [add_mul, add_mul, add_mul, mul_add, mul_add, add_mul]
      simp only [mul_assoc]
      have h1 : u.p1 * (v.p1 * (biH4 * w.p0)) = u.p1 * (v.p1 * (w.p0 * biH4)) := by
        rw [mul_comm biH4 w.p0]
      rw [h1, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (u.p0 * (v.p1 * (w.p1 * biH4))),
        add_comm (u.p1 * (v.p1 * (w.p0 * biH4))), add_assoc]
    · change (u.p0 * v.p0 + u.p1 * v.p1 * biH4) * w.p1 + (u.p0 * v.p1 + u.p1 * v.p0) * w.p0 =
        u.p0 * (v.p0 * w.p1 + v.p1 * w.p0) + u.p1 * (v.p0 * w.p0 + v.p1 * w.p1 * biH4)
      rw [add_mul, add_mul, mul_add, mul_add]
      simp only [mul_assoc]
      have h1 : u.p1 * (v.p1 * (biH4 * w.p1)) = u.p1 * (v.p1 * (w.p1 * biH4)) := by
        rw [mul_comm biH4 w.p1]
      rw [h1, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (u.p0 * (v.p1 * w.p0)), add_comm (u.p1 * (v.p1 * (w.p1 * biH4))),
        add_assoc]
  one := ⟨1, 0⟩
  one_mul u := hyperRing_ext
    (by change (1 : BiPoly) * u.p0 + 0 * u.p1 * biH4 = u.p0; simp)
    (by change (1 : BiPoly) * u.p1 + 0 * u.p0 = u.p1; simp)
  mul_one u := hyperRing_ext
    (by change u.p0 * (1 : BiPoly) + u.p1 * 0 * biH4 = u.p0; simp)
    (by change u.p0 * (0 : BiPoly) + u.p1 * 1 = u.p1; simp)
  mul_comm u v := by
    apply hyperRing_ext
    · change u.p0 * v.p0 + u.p1 * v.p1 * biH4 = v.p0 * u.p0 + v.p1 * u.p1 * biH4
      rw [mul_comm u.p0 v.p0, mul_comm u.p1 v.p1]
    · change u.p0 * v.p1 + u.p1 * v.p0 = v.p0 * u.p1 + v.p1 * u.p0
      rw [mul_comm u.p0 v.p1, mul_comm u.p1 v.p0, add_comm]

private theorem hyperRing_finSum_p0 (n : Nat) (f : Nat → HyperRing) :
    (finSum n f).p0 = finSum n (fun i => (f i).p0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    change (finSum k f).p0 + (f k).p0 = _
    rw [ih]

private theorem hyperRing_finSum_p1 (n : Nat) (f : Nat → HyperRing) :
    (finSum n f).p1 = finSum n (fun i => (f i).p1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    change (finSum k f).p1 + (f k).p1 = _
    rw [ih]

private theorem biStd_comp_mul_homog {d e : Nat} (p q : BiPoly) (hq : IsHomog biStdGraded e q) :
    biStdGraded.comp d (p * q) = if d < e then 0 else biStdGraded.comp (d - e) p * q := by
  rw [biStdGraded.comp_mul]
  by_cases hde : d < e
  · rw [if_pos hde]
    apply finSum_eq_zero; intro i hi
    rw [comp_eq_zero_of_isHomog_ne biStdGraded hq (by omega), mul_zero]
  · rw [if_neg hde]
    rw [finSum_single (j := d - e) (by omega) (fun i _ hne => by
      rw [comp_eq_zero_of_isHomog_ne biStdGraded hq (by omega), mul_zero])]
    have hrem : d - (d - e) = e := by omega
    rw [hrem, hq]

private def hyperGraded : NatGradedRing HyperRing where
  comp d u := ⟨biStdGraded.comp d u.p0, if d < 2 then 0 else biStdGraded.comp (d - 2) u.p1⟩
  exists_degBound u := by
    obtain ⟨N0, hN0, hs0⟩ := biStdGraded.exists_degBound u.p0
    obtain ⟨N1, hN1, hs1⟩ := biStdGraded.exists_degBound u.p1
    refine ⟨max N0 (N1 + 2), ?_, ?_⟩
    · intro d hd
      apply hyperRing_ext
      · exact hN0 d (Nat.le_trans (Nat.le_max_left _ _) hd)
      · split
        · rfl
        · exact hN1 (d - 2) (by have := Nat.le_trans (Nat.le_max_right N0 (N1 + 2)) hd; omega)
    · apply hyperRing_ext
      · rw [hyperRing_finSum_p0]
        rw [← finSum_extend (m := N0) (n := max N0 (N1 + 2)) (Nat.le_max_left _ _)
          (fun i hi _ => hN0 i hi)]
        exact hs0
      · rw [hyperRing_finSum_p1]
        have hlen : max N0 (N1 + 2) = (max N0 (N1 + 2) - 2) + 2 := by
          have := Nat.le_max_right N0 (N1 + 2); omega
        rw [hlen, finSum_shift_left (max N0 (N1 + 2) - 2) 2 _ (fun i hi => if_pos hi)]
        have hcongr : finSum (max N0 (N1 + 2) - 2) (fun i =>
            if i + 2 < 2 then 0 else biStdGraded.comp (i + 2 - 2) u.p1) =
            finSum (max N0 (N1 + 2) - 2) (fun i => biStdGraded.comp i u.p1) := by
          apply finSum_congr; intro i _
          rw [if_neg (by omega), Nat.add_sub_cancel]
        rw [hcongr]
        rw [← finSum_extend (m := N1) (n := max N0 (N1 + 2) - 2)
          (by have := Nat.le_max_right N0 (N1 + 2); omega) (fun i hi _ => hN1 i hi)]
        exact hs1
  comp_zero d := hyperRing_ext (biStdGraded.comp_zero d) (by split; rfl; exact biStdGraded.comp_zero _)
  comp_one d := by
    by_cases hd : d = 0
    · subst hd
      apply hyperRing_ext
      · exact biStdGraded.comp_one 0
      · rfl
    · rw [if_neg hd]
      apply hyperRing_ext
      · change biStdGraded.comp d 1 = 0
        simpa [hd] using biStdGraded.comp_one d
      · split; rfl; exact biStdGraded.comp_zero _
  comp_add d u v := by
    apply hyperRing_ext
    · exact biStdGraded.comp_add d u.p0 v.p0
    · split
      · change (0 : BiPoly) = 0 + 0; simp
      · exact biStdGraded.comp_add (d - 2) u.p1 v.p1
  comp_neg d u := by
    apply hyperRing_ext
    · exact biStdGraded.comp_neg d u.p0
    · split
      · change (0 : BiPoly) = -0; simp
      · exact biStdGraded.comp_neg (d - 2) u.p1
  comp_mul d u v := by
    apply hyperRing_ext
    · rw [hyperRing_finSum_p0]
      change biStdGraded.comp d (u.p0 * v.p0 + u.p1 * v.p1 * biH4) =
        finSum (d + 1) (fun i =>
          biStdGraded.comp i u.p0 * biStdGraded.comp (d - i) v.p0 +
          (if i < 2 then 0 else biStdGraded.comp (i - 2) u.p1) *
          (if d - i < 2 then 0 else biStdGraded.comp (d - i - 2) v.p1) * biH4)
      rw [biStdGraded.comp_add, biStdGraded.comp_mul, finSum_add, biStd_comp_mul_homog _ _ biH4_homog]
      congr 1
      by_cases hd4 : d < 4
      · rw [if_pos hd4]
        symm
        apply finSum_eq_zero; intro i hi
        by_cases hi2 : i < 2
        · rw [if_pos hi2, zero_mul, zero_mul]
        · rw [if_neg hi2, if_pos (by omega), mul_zero, zero_mul]
      · rw [if_neg hd4, biStdGraded.comp_mul, finSum_mul_right]
        symm
        have hlen1 : d + 1 = (d - 1) + 2 := by omega
        rw [hlen1, finSum_shift_left (d - 1) 2 _ (fun i hi => by rw [if_pos hi, zero_mul, zero_mul])]
        rw [← finSum_extend (m := d - 4 + 1) (n := d - 1) (by omega) (fun i hi _ => by
          rw [if_neg (by omega), if_pos (by omega), mul_zero, zero_mul])]
        apply finSum_congr; intro i hi
        rw [if_neg (by omega), if_neg (by omega)]
        have h1 : i + 2 - 2 = i := by omega
        have h2 : d - (i + 2) - 2 = d - 4 - i := by omega
        rw [h1, h2]
    · rw [hyperRing_finSum_p1]
      change (if d < 2 then 0 else biStdGraded.comp (d - 2) (u.p0 * v.p1 + u.p1 * v.p0)) =
        finSum (d + 1) (fun i =>
          biStdGraded.comp i u.p0 * (if d - i < 2 then 0 else biStdGraded.comp (d - i - 2) v.p1) +
          (if i < 2 then 0 else biStdGraded.comp (i - 2) u.p1) * biStdGraded.comp (d - i) v.p0)
      rw [finSum_add]
      by_cases hd2 : d < 2
      · rw [if_pos hd2]
        have hz1 : finSum (d + 1) (fun i =>
            biStdGraded.comp i u.p0 * (if d - i < 2 then 0 else biStdGraded.comp (d - i - 2) v.p1)) = 0 :=
          finSum_eq_zero (fun i _ => by rw [if_pos (by omega), mul_zero])
        have hz2 : finSum (d + 1) (fun i =>
            (if i < 2 then 0 else biStdGraded.comp (i - 2) u.p1) * biStdGraded.comp (d - i) v.p0) = 0 :=
          finSum_eq_zero (fun i hi => by rw [if_pos (by omega), zero_mul])
        rw [hz1, hz2, add_zero]
      · rw [if_neg hd2, biStdGraded.comp_add, biStdGraded.comp_mul, biStdGraded.comp_mul]
        congr 1
        · rw [← finSum_extend (m := d - 2 + 1) (n := d + 1) (by omega)
            (fun i hi _ => by rw [if_pos (by omega), mul_zero])]
          apply finSum_congr; intro i hi
          rw [if_neg (by omega)]
          have : d - i - 2 = d - 2 - i := by omega
          rw [this]
        · have hlen : d + 1 = (d - 2 + 1) + 2 := by omega
          rw [hlen, finSum_shift_left (d - 2 + 1) 2 _ (fun i hi => by rw [if_pos hi, zero_mul])]
          apply finSum_congr; intro i _
          rw [if_neg (by omega)]
          have h1 : i + 2 - 2 = i := by omega
          have h2 : d - (i + 2) = d - 2 - i := by omega
          rw [h1, h2]
  comp_comp d e u := by
    by_cases hde : d = e
    · subst hde
      rw [if_pos rfl]
      apply hyperRing_ext
      · simpa using biStdGraded.comp_comp d d u.p0
      · split
        · rfl
        · simpa using biStdGraded.comp_comp (d - 2) (d - 2) u.p1
    · rw [if_neg hde]
      apply hyperRing_ext
      · change biStdGraded.comp d (biStdGraded.comp e u.p0) = 0
        simpa [hde] using biStdGraded.comp_comp d e u.p0
      · by_cases hd2 : d < 2
        · change (if d < 2 then (0 : BiPoly) else _) = 0
          rw [if_pos hd2]
        · change (if d < 2 then (0 : BiPoly) else _) = 0
          rw [if_neg hd2]
          by_cases he2 : e < 2
          · rw [if_pos he2]; exact biStdGraded.comp_zero _
          · rw [if_neg he2]
            have hne : d - 2 ≠ e - 2 := by omega
            simpa [hne] using biStdGraded.comp_comp (d - 2) (e - 2) u.p1

private def phiHyper : GradedRingHom biStdGraded hyperGraded where
  toFun a := ⟨a, 0⟩
  map_zero := rfl
  map_one := rfl
  map_add a b := hyperRing_ext rfl (by change (0 : BiPoly) = 0 + 0; simp)
  map_mul a b := hyperRing_ext
    (by change a * b = a * b + 0 * 0 * biH4; simp)
    (by change (0 : BiPoly) = a * 0 + 0 * b; simp)
  map_comp d a := hyperRing_ext rfl
    (by change (if d < 2 then (0 : BiPoly) else biStdGraded.comp (d - 2) 0) = 0
        split; rfl; exact biStdGraded.comp_zero _)

private theorem biPoly_split_xy (p : BiPoly) (h0 : p.coeff 0 0 = 0) :
    ∃ u v : BiPoly, p = biX * u + biY * v := by
  let u : BiPoly := ⟨fun i j => p.coeff (i + 1) j, by
    obtain ⟨N, hN⟩ := p.bound
    exact ⟨N, fun i j hij => hN (i + 1) j (by omega)⟩⟩
  let v : BiPoly := ⟨fun i j => if i = 0 then p.coeff 0 (j + 1) else 0, by
    obtain ⟨N, hN⟩ := p.bound
    refine ⟨N, fun i j hij => ?_⟩
    split
    · rename_i hi; subst hi; exact hN 0 (j + 1) (by omega)
    · rfl⟩
  refine ⟨u, v, ?_⟩
  apply biPoly_ext; intro i j
  have hx : (biX * u).coeff i j = if 1 ≤ i then p.coeff i j else 0 := by
    have := biX_pow_mul_coeff 1 u i j
    rw [pow_one] at this
    rw [this]
    split
    · rename_i h1; change p.coeff (i - 1 + 1) j = p.coeff i j; congr 1; omega
    · rfl
  have hy : (biY * v).coeff i j = if i = 0 ∧ 1 ≤ j then p.coeff 0 j else 0 := by
    change finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
      (if a = 0 ∧ b = 1 then (1 : Int) else 0) * (if i - a = 0 then p.coeff 0 (j - b + 1) else 0))) = _
    by_cases hj : 1 ≤ j
    · rw [finSum_single (j := 0) (by omega) (fun a _ hne =>
        finSum_eq_zero (fun b _ => by rw [if_neg (by omega), zero_mul]))]
      rw [finSum_single (j := 1) (by omega) (fun b _ hne => by rw [if_neg (by omega), zero_mul])]
      rw [Nat.sub_zero, if_pos ⟨rfl, rfl⟩, one_mul]
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl, if_pos ⟨rfl, hj⟩]
        congr 1; omega
      · rw [if_neg hi, if_neg (by omega)]
    · rw [if_neg (by omega)]
      apply finSum_eq_zero; intro a _
      apply finSum_eq_zero; intro b hb
      rw [if_neg (by omega), zero_mul]
  change p.coeff i j = (biX * u).coeff i j + (biY * v).coeff i j
  rw [hx, hy]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp [h0]
    · simp [show 1 ≤ j by omega]
  · simp [show 1 ≤ i by omega, hi]

private theorem hyper_radGen : RadGenInDegOne hyperGraded := by
  intro d hd g hg
  have hp0_0 : g.p0.coeff 0 0 = 0 := by
    have h := congrArg (fun w : HyperRing => w.p0.coeff 0 0) hg
    change (if 0 + 1 * 0 = d then g.p0.coeff 0 0 else 0) = g.p0.coeff 0 0 at h
    rw [if_neg (by omega)] at h
    exact h.symm
  obtain ⟨u, v, huv⟩ := biPoly_split_xy g.p0 hp0_0
  have hH4 : biH4 = biX * biMono 3 0 1 + biY * biMono 0 3 1 := by
    rw [biH4, biX, biY, biMono_mul, biMono_mul]
    simp
  refine ⟨2, by omega, 2,
    fun i => if i = 0 then ⟨biX, 0⟩ else ⟨biY, 0⟩,
    fun i => if i = 0
      then ⟨u * g.p0 + g.p1 * g.p1 * biMono 3 0 1, u * g.p1 + g.p1 * u⟩
      else ⟨v * g.p0 + g.p1 * g.p1 * biMono 0 3 1, v * g.p1 + g.p1 * v⟩,
    ?_, ?_⟩
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      apply hyperRing_ext
      · apply biPoly_ext; intro a b
        change (if a + 1 * b = 1 then (if a = 1 ∧ b = 0 then (1 : Int) else 0) else 0) =
          if a = 1 ∧ b = 0 then 1 else 0
        by_cases h : a = 1 ∧ b = 0
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [if_neg h]; split <;> rfl
      · rfl
    · dsimp only
      rw [if_neg hi0]
      apply hyperRing_ext
      · apply biPoly_ext; intro a b
        change (if a + 1 * b = 1 then (if a = 0 ∧ b = 1 then (1 : Int) else 0) else 0) =
          if a = 0 ∧ b = 1 then 1 else 0
        by_cases h : a = 0 ∧ b = 1
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [if_neg h]; split <;> rfl
      · rfl
  · simp only [finSum, zero_add, ite_true, show (1 : Nat) ≠ 0 by omega, ite_false]
    rw [pow_two]
    apply hyperRing_ext
    · change (biX * (u * g.p0 + g.p1 * g.p1 * biMono 3 0 1) + 0 * _ * biH4) +
        (biY * (v * g.p0 + g.p1 * g.p1 * biMono 0 3 1) + 0 * _ * biH4) =
        g.p0 * g.p0 + g.p1 * g.p1 * biH4
      simp only [zero_mul, add_zero]
      rw [mul_add, mul_add]
      have h1 : biX * (u * g.p0) + biY * (v * g.p0) = g.p0 * g.p0 := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← huv]
      have h2 : biX * (g.p1 * g.p1 * biMono 3 0 1) + biY * (g.p1 * g.p1 * biMono 0 3 1) =
          g.p1 * g.p1 * biH4 := by
        rw [hH4, mul_add]
        have ha : biX * (g.p1 * g.p1 * biMono 3 0 1) = g.p1 * g.p1 * (biX * biMono 3 0 1) := by
          rw [mul_comm biX, mul_assoc, mul_comm (biMono 3 0 1) biX]
        have hb : biY * (g.p1 * g.p1 * biMono 0 3 1) = g.p1 * g.p1 * (biY * biMono 0 3 1) := by
          rw [mul_comm biY, mul_assoc, mul_comm (biMono 0 3 1) biY]
        rw [ha, hb]
      rw [add_assoc, ← add_assoc (biX * (g.p1 * g.p1 * biMono 3 0 1)),
        add_comm (biX * (g.p1 * g.p1 * biMono 3 0 1)) (biY * (v * g.p0)),
        ← add_assoc, ← add_assoc (biX * (u * g.p0)), h1, add_assoc, h2]
    · change (biX * (u * g.p1 + g.p1 * u) + 0 * _) + (biY * (v * g.p1 + g.p1 * v) + 0 * _) =
        g.p0 * g.p1 + g.p1 * g.p0
      simp only [zero_mul, add_zero]
      rw [mul_add, mul_add]
      have h1 : biX * (u * g.p1) + biY * (v * g.p1) = g.p0 * g.p1 := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← huv]
      have h2 : biX * (g.p1 * u) + biY * (g.p1 * v) = g.p1 * g.p0 := by
        rw [mul_comm g.p1 u, mul_comm g.p1 v, ← mul_assoc, ← mul_assoc, ← add_mul, ← huv, mul_comm]
      rw [add_assoc, ← add_assoc (biX * (g.p1 * u)),
        add_comm (biX * (g.p1 * u)) (biY * (v * g.p1)),
        ← add_assoc, ← add_assoc (biX * (u * g.p1)), h1, add_assoc, h2]

private def evalYZero (p : BiPoly) : UniPoly :=
  ⟨fun i => p.coeff i 0, by
    obtain ⟨N, hN⟩ := p.bound
    exact ⟨N, fun i hi => hN i 0 (by omega)⟩⟩

private theorem evalYZero_add (p q : BiPoly) :
    evalYZero (p + q) = evalYZero p + evalYZero q :=
  uniPoly_ext fun _ => rfl

private theorem evalYZero_mul (p q : BiPoly) :
    evalYZero (p * q) = evalYZero p * evalYZero q := by
  apply uniPoly_ext; intro i
  change finSum (i + 1) (fun a => finSum 1 (fun b => p.coeff a b * q.coeff (i - a) (0 - b))) =
    finSum (i + 1) (fun a => p.coeff a 0 * q.coeff (i - a) 0)
  apply finSum_congr; intro a _
  simp [finSum]

private theorem evalYZero_biH4 : evalYZero biH4 = uniMono 4 1 := by
  apply uniPoly_ext; intro i
  change (if i = 4 ∧ (0 : Nat) = 0 then (1 : Int) else 0) +
    (if i = 0 ∧ (0 : Nat) = 4 then (1 : Int) else 0) = if i = 4 then 1 else 0
  simp

private def evalSign (sgn : Int) (hsgn : sgn * sgn = 1) :
    GradedRingHom hyperGraded uniGraded where
  toFun u := evalYZero u.p0 + uniMono 2 sgn * evalYZero u.p1
  map_zero := by
    have hz : evalYZero biZero = 0 := uniPoly_ext fun _ => rfl
    change evalYZero biZero + uniMono 2 sgn * evalYZero biZero = 0
    rw [hz, mul_zero, add_zero]
  map_one := by
    have h1 : evalYZero biOne = 1 := uniPoly_ext fun i => by
      change (if i = 0 ∧ (0 : Nat) = 0 then (1 : Int) else 0) = if i = 0 then 1 else 0
      simp
    have h0 : evalYZero biZero = 0 := uniPoly_ext fun _ => rfl
    change evalYZero biOne + uniMono 2 sgn * evalYZero biZero = 1
    rw [h1, h0, mul_zero, add_zero]
  map_add u v := by
    change evalYZero (u.p0 + v.p0) + uniMono 2 sgn * evalYZero (u.p1 + v.p1) =
      (evalYZero u.p0 + uniMono 2 sgn * evalYZero u.p1) +
      (evalYZero v.p0 + uniMono 2 sgn * evalYZero v.p1)
    rw [evalYZero_add, evalYZero_add, mul_add, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc (evalYZero v.p0), add_comm (evalYZero v.p0), add_assoc]
  map_mul u v := by
    change evalYZero (u.p0 * v.p0 + u.p1 * v.p1 * biH4) +
        uniMono 2 sgn * evalYZero (u.p0 * v.p1 + u.p1 * v.p0) =
      (evalYZero u.p0 + uniMono 2 sgn * evalYZero u.p1) *
      (evalYZero v.p0 + uniMono 2 sgn * evalYZero v.p1)
    rw [evalYZero_add, evalYZero_add, evalYZero_mul, evalYZero_mul, evalYZero_mul,
      evalYZero_mul, evalYZero_mul, evalYZero_biH4]
    have hsq : uniMono 2 sgn * uniMono 2 sgn = uniMono 4 1 := by
      rw [uniMono_mul, hsgn]
    rw [mul_add, add_mul, mul_add, mul_add]
    have hterm : uniMono 2 sgn * evalYZero u.p1 * (uniMono 2 sgn * evalYZero v.p1) =
        evalYZero u.p1 * evalYZero v.p1 * uniMono 4 1 := by
      rw [← hsq]
      calc uniMono 2 sgn * evalYZero u.p1 * (uniMono 2 sgn * evalYZero v.p1)
          = uniMono 2 sgn * (evalYZero u.p1 * (uniMono 2 sgn * evalYZero v.p1)) := mul_assoc _ _ _
        _ = uniMono 2 sgn * (uniMono 2 sgn * (evalYZero u.p1 * evalYZero v.p1)) := by
            rw [← mul_assoc (evalYZero u.p1), mul_comm (evalYZero u.p1), mul_assoc]
        _ = (uniMono 2 sgn * uniMono 2 sgn) * (evalYZero u.p1 * evalYZero v.p1) := (mul_assoc _ _ _).symm
        _ = evalYZero u.p1 * evalYZero v.p1 * (uniMono 2 sgn * uniMono 2 sgn) := mul_comm _ _
    have hcross1 : evalYZero u.p0 * (uniMono 2 sgn * evalYZero v.p1) =
        uniMono 2 sgn * (evalYZero u.p0 * evalYZero v.p1) := by
      rw [← mul_assoc, mul_comm (evalYZero u.p0), mul_assoc]
    have hcross2 : uniMono 2 sgn * evalYZero u.p1 * evalYZero v.p0 =
        uniMono 2 sgn * (evalYZero u.p1 * evalYZero v.p0) := mul_assoc _ _ _
    rw [hterm, hcross1, hcross2, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc (evalYZero u.p1 * evalYZero v.p1 * uniMono 4 1),
      add_comm (evalYZero u.p1 * evalYZero v.p1 * uniMono 4 1),
      add_assoc, ← add_assoc (uniMono 2 sgn * (evalYZero u.p0 * evalYZero v.p1)),
      add_comm (uniMono 2 sgn * (evalYZero u.p1 * evalYZero v.p0)) (evalYZero u.p1 * evalYZero v.p1 * uniMono 4 1),
      ← add_assoc]
  map_comp d u := by
    apply uniPoly_ext; intro i
    have hshift : ∀ (q : UniPoly) (k : Nat),
        (uniMono 2 sgn * q).coeff k = if 2 ≤ k then sgn * q.coeff (k - 2) else 0 := by
      intro q k
      change finSum (k + 1) (fun a => (if a = 2 then sgn else 0) * q.coeff (k - a)) = _
      by_cases hk : 2 ≤ k
      · rw [if_pos hk, finSum_single (j := 2) (by omega) (fun a _ hne => by rw [if_neg hne, zero_mul])]
        simp
      · rw [if_neg hk]
        exact finSum_eq_zero (fun a ha => by rw [if_neg (by omega), zero_mul])
    change (if i = d then (evalYZero u.p0).coeff d + (uniMono 2 sgn * evalYZero u.p1).coeff d else 0) =
      (evalYZero (biStdGraded.comp d u.p0)).coeff i +
      (uniMono 2 sgn * evalYZero (if d < 2 then 0 else biStdGraded.comp (d - 2) u.p1)).coeff i
    rw [hshift, hshift]
    by_cases hid : i = d
    · subst hid
      rw [if_pos rfl]
      change u.p0.coeff i 0 + (if 2 ≤ i then sgn * u.p1.coeff (i - 2) 0 else 0) =
        (if i + 1 * 0 = i then u.p0.coeff i 0 else 0) +
        if 2 ≤ i then sgn * (evalYZero (if i < 2 then 0 else biStdGraded.comp (i - 2) u.p1)).coeff (i - 2) else 0
      simp only [Nat.mul_zero, Nat.add_zero, ite_true]
      congr 1
      by_cases hi2 : 2 ≤ i
      · rw [if_pos hi2, if_pos hi2, if_neg (by omega)]
        change sgn * u.p1.coeff (i - 2) 0 =
          sgn * (if (i - 2) + 1 * 0 = i - 2 then u.p1.coeff (i - 2) 0 else 0)
        simp
      · rw [if_neg hi2, if_neg hi2]
    · rw [if_neg hid]
      have h0 : (evalYZero (biStdGraded.comp d u.p0)).coeff i = 0 := by
        change (if i + 1 * 0 = d then u.p0.coeff i 0 else 0) = 0
        rw [if_neg (by omega)]
      have h1 : (if 2 ≤ i then
          sgn * (evalYZero (if d < 2 then 0 else biStdGraded.comp (d - 2) u.p1)).coeff (i - 2)
          else 0) = 0 := by
        split
        · rename_i hi2
          split
          · change sgn * (0 : Int) = 0; rw [mul_zero]
          · rename_i hd2
            change sgn * (if (i - 2) + 1 * 0 = d - 2 then u.p1.coeff (i - 2) 0 else 0) = 0
            rw [if_neg (by omega), mul_zero]
        · rfl
      rw [h0, h1, add_zero]

private def zeroPrimeUni : HomogPrime uniGraded where
  mem p := p = 0
  zero_mem := rfl
  add_mem {x y} hx hy := by rw [hx, hy, add_zero]
  neg_mem {x} hx := by rw [hx, neg_zero]
  mul_mem_left r {x} hx := by rw [hx, mul_zero]
  one_not_mem h := by
    have h0 : (1 : UniPoly).coeff 0 = 0 := congrArg (fun u => u.coeff 0) h
    change (1 : Int) = 0 at h0
    omega
  prime := uniPoly_domain
  homog {x} hx d := by rw [hx]; exact uniGraded.comp_zero d

private theorem part5_main :
    ∃ (A R : Type) (_ : CommRing A) (_ : CommRing R)
      (GA : NatGradedRing A) (GR : NatGradedRing R)
      (Φ : GradedRingHom GA GR),
      GenInDegOne GA ∧ RadGenInDegOne GR ∧ BijOnDeg Φ 0 ∧ BijOnDeg Φ 1 ∧
      (∀ q : ProjPoint GR, InProjDom Φ q) ∧
      (∃ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
        q₁ ≠ q₂ ∧ projMap Φ q₁ h₁ = projMap Φ q₂ h₂) ∧
      (∃ s : A, IsHomog GA 1 s ∧ ¬ IsLocSurj Φ 1 s) := by
  have hbij0 : BijOnDeg phiHyper 0 := by
    constructor
    · intro y hy
      have hp1 : y.p1 = 0 := by
        have := congrArg (fun u : HyperRing => u.p1) hy
        simpa [hyperGraded] using this.symm
      have hp0 : IsHomog biStdGraded 0 y.p0 := congrArg (fun u : HyperRing => u.p0) hy
      exact ⟨y.p0, hp0, hyperRing_ext rfl hp1.symm⟩
    · intro x₁ x₂ _ _ h
      exact congrArg (fun u : HyperRing => u.p0) h
  have hbij1 : BijOnDeg phiHyper 1 := by
    constructor
    · intro y hy
      have hp1 : y.p1 = 0 := by
        have := congrArg (fun u : HyperRing => u.p1) hy
        simpa [hyperGraded] using this.symm
      have hp0 : IsHomog biStdGraded 1 y.p0 := congrArg (fun u : HyperRing => u.p0) hy
      exact ⟨y.p0, hp0, hyperRing_ext rfl hp1.symm⟩
    · intro x₁ x₂ _ _ h
      exact congrArg (fun u : HyperRing => u.p0) h
  have hall_dom : ∀ q : ProjPoint hyperGraded, InProjDom phiHyper q :=
    (part2_main Unit BiPoly HyperRing biStdGraded hyperGraded phiHyper
      ⟨fun _ => pullbackPrime (evalSign 1 rfl) zeroPrimeUni⟩ hbij1.1 hyper_radGen).1
  refine ⟨BiPoly, HyperRing, instCommRingBiPoly, instCommRingHyperRing,
    biStdGraded, hyperGraded, phiHyper, biStdGenInDegOne, hyper_radGen, hbij0, hbij1, hall_dom, ?_, ?_⟩
  · -- Non-injectivity of projMap phiHyper: 2-to-1 fiber over (y)
    let evP := evalSign 1 (by decide)
    let evM := evalSign (-1) (by decide)
    let pP : HomogPrime hyperGraded := pullbackPrime evP zeroPrimeUni
    let pM : HomogPrime hyperGraded := pullbackPrime evM zeroPrimeUni
    have hx_hom : IsHomog hyperGraded 1 ⟨biX, 0⟩ := by
      apply hyperRing_ext
      · apply biPoly_ext; intro i j
        change (if i + 1 * j = 1 then (if i = 1 ∧ j = 0 then (1 : Int) else 0) else 0) =
          if i = 1 ∧ j = 0 then 1 else 0
        by_cases h : i = 1 ∧ j = 0
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [if_neg h]; split <;> rfl
      · rfl
    have hx_notP : ¬ pP.mem ⟨biX, 0⟩ := by
      intro h
      have hc := congrArg (fun u : UniPoly => u.coeff 1) h
      change (1 : Int) + (uniMono 2 1 * evalYZero 0).coeff 1 = 0 at hc
      have hz : evalYZero 0 = 0 := uniPoly_ext fun _ => rfl
      rw [hz, mul_zero] at hc
      change (1 : Int) + 0 = 0 at hc
      omega
    have hx_notM : ¬ pM.mem ⟨biX, 0⟩ := by
      intro h
      have hc := congrArg (fun u : UniPoly => u.coeff 1) h
      change (1 : Int) + (uniMono 2 (-1) * evalYZero 0).coeff 1 = 0 at hc
      have hz : evalYZero 0 = 0 := uniPoly_ext fun _ => rfl
      rw [hz, mul_zero] at hc
      change (1 : Int) + 0 = 0 at hc
      omega
    let q₁ : ProjPoint hyperGraded := ⟨pP, ⟨1, Nat.le_refl 1, ⟨biX, 0⟩, hx_hom, hx_notP⟩⟩
    let q₂ : ProjPoint hyperGraded := ⟨pM, ⟨1, Nat.le_refl 1, ⟨biX, 0⟩, hx_hom, hx_notM⟩⟩
    refine ⟨q₁, q₂, hall_dom q₁, hall_dom q₂, ?_, ?_⟩
    · intro heq
      let test : HyperRing := ⟨-(biX ^ 2), 1⟩
      have h1 : q₁.ideal.mem test := by
        change evalYZero (-(biX ^ 2)) + uniMono 2 1 * evalYZero 1 = 0
        apply uniPoly_ext; intro i
        have hbi1 : evalYZero 1 = 1 := uniPoly_ext fun k => by
          change (if k = 0 ∧ (0 : Nat) = 0 then (1 : Int) else 0) = if k = 0 then 1 else 0; simp
        rw [hbi1, mul_one, biX_pow]
        change -(if i = 2 ∧ (0 : Nat) = 0 then (1 : Int) else 0) + (if i = 2 then (1 : Int) else 0) = 0
        by_cases hi : i = 2
        · subst hi; simp
        · simp [hi]
      have h2 : q₂.ideal.mem test := by rw [← heq]; exact h1
      change evalYZero (-(biX ^ 2)) + uniMono 2 (-1) * evalYZero 1 = 0 at h2
      have hbi1 : evalYZero 1 = 1 := uniPoly_ext fun k => by
        change (if k = 0 ∧ (0 : Nat) = 0 then (1 : Int) else 0) = if k = 0 then 1 else 0; simp
      rw [hbi1, mul_one, biX_pow] at h2
      have hc := congrArg (fun u : UniPoly => u.coeff 2) h2
      change -(if (2 : Nat) = 2 ∧ (0 : Nat) = 0 then (1 : Int) else 0) +
        (if (2 : Nat) = 2 then (-1 : Int) else 0) = 0 at hc
      simp at hc
    · apply projPoint_ext; intro a
      have hz : evalYZero 0 = 0 := uniPoly_ext fun _ => rfl
      change (evalYZero a + uniMono 2 1 * evalYZero 0 = 0) ↔
        (evalYZero a + uniMono 2 (-1) * evalYZero 0 = 0)
      simp only [hz, mul_zero, add_zero]
  · -- Non-surjectivity on A_{(x)} -> R_{(x)}
    have hx_hom : IsHomog biStdGraded 1 biX := by
      apply biPoly_ext; intro i j
      change (if i + 1 * j = 1 then (if i = 1 ∧ j = 0 then (1 : Int) else 0) else 0) =
        if i = 1 ∧ j = 0 then 1 else 0
      by_cases h : i = 1 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [if_neg h]; split <;> rfl
    refine ⟨biX, hx_hom, ?_⟩
    intro hsurj
    have hw_hom : IsHomog hyperGraded (2 * 1) ⟨0, 1⟩ := by
      apply hyperRing_ext
      · exact biStdGraded.comp_zero 2
      · change biStdGraded.comp 0 1 = 1
        exact isHomog_one biStdGraded
    obtain ⟨j, m, a, _, hm⟩ := hsurj 2 ⟨0, 1⟩ hw_hom
    have hpow : ∀ k, (phiHyper.toFun biX) ^ k = ⟨biX ^ k, 0⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ, ih, pow_succ]
        apply hyperRing_ext
        · change biX ^ r * biX + 0 * 0 * biH4 = biX ^ r * biX; simp
        · change biX ^ r * 0 + 0 * biX = 0; simp
    rw [hpow m, hpow 2, hpow j] at hm
    have hp1 : (⟨biX ^ m, 0⟩ * (⟨biX ^ 2, 0⟩ * phiHyper.toFun a - ⟨biX ^ j, 0⟩ * ⟨0, 1⟩)).p1 = 0 := by
      rw [hm]; rfl
    change biX ^ m * ((biX ^ 2 * 0 + 0 * a) - (biX ^ j * 1 + 0 * 0)) + 0 * _ = 0 at hp1
    simp only [mul_zero, zero_mul, add_zero, mul_one, zero_sub, mul_neg] at hp1
    have hneg : biX ^ m * biX ^ j = 0 := my_neg_eq_zero hp1
    rw [← pow_add, biX_pow] at hneg
    have hc := congrArg (fun u : BiPoly => u.coeff (m + j) 0) hneg
    change (if m + j = m + j ∧ (0 : Nat) = 0 then (1 : Int) else 0) = 0 at hc
    simp at hc

/-! ## Section 9: Assembly of `OMA.S_mo_495475.main` -/

private theorem main_proved : type_of% @OMA.S_mo_495475.main :=
  ⟨part1_main, part2_main, part3_main, part4_main, part5_main⟩

end OMA.P_mo_495475

theorem OMA.solution : type_of% @OMA.S_mo_495475.main :=
  OMA.P_mo_495475.main_proved
