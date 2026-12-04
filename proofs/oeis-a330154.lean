import OMAStatements.S_oeis_a330154

open Finset Filter OMA.S_oeis_a330154
namespace OMA.A330154Proof

noncomputable def v (k : ℕ) : ℕ := nextValue (k+1) (records k).1 (records k).2
noncomputable def J (k : ℕ) : ℤ := jump (k+1) (v k)
def S (k : ℕ) : ℤ := (k : ℤ) + 1
noncomputable def D (k : ℕ) : ℕ := (J k - 1).toNat

theorem step (k : ℕ) : records (k+1) =
    (insert (v k) (records k).1, insert (S k, J k) (records k).2) := rfl

theorem memV {k x : ℕ} : x ∈ (records k).1 ↔ ∃ i < k, v i = x := by
  induction k with
  | zero => simp [records]
  | succ k ih =>
    rw [step]
    simp only [Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = k
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem memE {k : ℕ} {x y : ℤ} : (x,y) ∈ (records k).2 ↔
    ∃ i < k, x = S i ∧ y = J i := by
  induction k with
  | zero => simp [records]
  | succ k ih =>
    rw [step]
    simp only [Finset.mem_insert, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩)
      · exact ⟨k, by omega, rfl, rfl⟩
      · exact ⟨i, by omega, rfl, rfl⟩
    · rintro ⟨i,hi,rfl,rfl⟩
      by_cases h : i = k
      · left; subst i; exact ⟨rfl,rfl⟩
      · exact Or.inr ⟨i,by omega,rfl,rfl⟩

abbrev Path (k : ℕ) := Relation.ReflTransGen (fun x y : ℤ => (x,y) ∈ (records k).2)

theorem sink {k : ℕ} {x y : ℤ} (hx : S k ≤ x) (he : (x,y) ∈ (records k).2) : False := by
  obtain ⟨i,hi,he,_⟩ := memE.mp he
  dsimp [S] at *
  omega

theorem pathLe {k : ℕ} {x : ℤ} (hp : Path k x (S k)) : x ≤ S k := by
  rcases hp.cases_head with (rfl | ⟨z,hz,_⟩)
  · exact le_rfl
  · exact le_of_not_ge (fun h => sink h hz)

theorem edgeValue {k i : ℕ} {y : ℤ} (h : (S i,y) ∈ (records k).2) : y = J i := by
  obtain ⟨j,_,hij,hy⟩ := memE.mp h
  have he : i = j := by dsimp [S] at hij; omega
  simpa [he] using hy

theorem uniqueSink {k : ℕ} {x y z : ℤ} (hy : S k ≤ y) (hz : S k ≤ z)
    (p : Path k x y) (q : Path k x z) : y = z := by
  have hcon := Relation.church_rosser (r := fun a b : ℤ => (a,b) ∈ (records k).2) (by
    intro a b c hab hac
    obtain ⟨i,_,hei,heb⟩ := memE.mp hab
    have hec := edgeValue (k := k) (i := i) (show (S i,c) ∈ (records k).2 by rwa [← hei])
    subst c
    rw [heb]
    exact ⟨_, .refl, .refl⟩) p q
  obtain ⟨w, h₁, h₂⟩ := hcon
  have h₃ : y = w := by
    rcases h₁.cases_head with he|⟨u,hu,_⟩
    · exact he
    · exact (sink hy hu).elim
  have h₄ : z = w := by
    rcases h₂.cases_head with he|⟨u,hu,_⟩
    · exact he
    · exact (sink hz hu).elim
  exact h₃.trans h₄.symm

theorem pathMono {k l : ℕ} {x y : ℤ} (h : k ≤ l) (hp : Path k x y) : Path l x y := by
  induction hp with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨i,hi,ha,hb⟩ := memE.mp he
    exact ih.tail (memE.mpr ⟨i,hi.trans_le h,ha,hb⟩)

theorem nonprimeEven {b : ℕ} (hb : 2 ≤ b) : ¬ Nat.Prime (2*b) := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (show 2 ∣ 2*b from ⟨b,rfl⟩) with h|h <;> omega

theorem existsAd (k : ℕ) : ∃ c, admissible (k+1) (records k).1 (records k).2 c := by
  let b := (records k).1.sup id + ((records k).2.image Prod.snd).sup Int.toNat + 2
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hj : jump (k+1) (2*b) = S k + ((2*b : ℕ) : ℤ) := by simp [jump, nonprimeEven hb, S]
  refine ⟨2*b, by omega, ?_, ?_, ?_, ?_⟩
  · intro h
    have ht := Finset.le_sup (f := id) h
    dsimp [id] at ht
    dsimp [b] at ht hb
    omega
  · rw [hj]; dsimp [S]; omega
  · rw [hj]
    intro h
    have ht := Finset.le_sup (f := Int.toNat) h
    dsimp [b, S] at ht
    omega
  · rw [hj]
    intro h
    have ht := pathLe (k := k) h
    omega

theorem infEq (k : ℕ) : v k = sInf {x : ℕ | admissible (k+1) (records k).1 (records k).2 x} := by
  let A : Set ℕ := {x | admissible (k+1) (records k).1 (records k).2 x}
  have h : admissible (k+1) (records k).1 (records k).2 (sInf A) := Nat.sInf_mem (existsAd k)
  have hp := h.1
  change ((Nat.toPNat' (sInf A) : ℕ+) : ℕ) = sInf A
  rw [Nat.toPNat']
  change sInf A - 1 + 1 = sInf A
  omega

theorem chosen (k : ℕ) : admissible (k+1) (records k).1 (records k).2 (v k) := by
  rw [infEq]
  exact Nat.sInf_mem (existsAd k)

theorem minimal {k c : ℕ} (h : admissible (k+1) (records k).1 (records k).2 c) : v k ≤ c := by
  rw [infEq]
  exact Nat.sInf_le h

theorem posV (k : ℕ) : 0 < v k := (chosen k).1

theorem posJ (k : ℕ) : 1 < J k := (chosen k).2.2.1

theorem castD (k : ℕ) : S (D k) = J k := by
  have h := posJ k
  dsimp [D, S]
  omega

theorem injectV : Function.Injective v := by
  intro i j h
  rcases lt_trichotomy i j with hlt|rfl|hlt
  · exact ((chosen j).2.1 (memV.mpr ⟨i,hlt,h⟩)).elim
  · rfl
  · exact ((chosen i).2.1 (memV.mpr ⟨j,hlt,h.symm⟩)).elim

theorem injectD : Function.Injective D := by
  intro i j he
  have h : J i = J j := by rw [← castD, ← castD, he]
  rcases lt_trichotomy i j with hlt|rfl|hlt
  · exact ((chosen j).2.2.2.1 (mem_image.mpr ⟨(S i,J i),memE.mpr ⟨i,hlt,rfl,rfl⟩,h⟩)).elim
  · rfl
  · exact ((chosen i).2.2.2.1 (mem_image.mpr ⟨(S j,J j),memE.mpr ⟨j,hlt,rfl,rfl⟩,h.symm⟩)).elim

theorem primeRule {k : ℕ} (h : Nat.Prime (v k)) : v k < k ∧ D k + v k = k := by
  have hJ : J k = S k - (v k : ℤ) := by simp [J, jump, h, S]
  have hh := posJ k
  have hd := castD k
  dsimp [S] at *
  omega

theorem otherRule {k : ℕ} (h : ¬ Nat.Prime (v k)) : D k = k + v k := by
  have hJ : J k = S k + (v k : ℤ) := by simp [J, jump, h, S]
  have hd := castD k
  dsimp [S] at *
  omega

theorem destMem {k d : ℕ} : S d ∈ (records k).2.image Prod.snd ↔ ∃ i < k, D i = d := by
  constructor
  · intro hm
    obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp hm
    obtain ⟨i,hi,_,hy⟩ := memE.mp hm
    have h := castD i
    change y = S d at he
    dsimp [S] at *
    exact ⟨i,hi,by omega⟩
  · rintro ⟨i,hi,rfl⟩
    exact mem_image.mpr ⟨(S i,J i),memE.mpr ⟨i,hi,rfl,rfl⟩,(castD i).symm⟩

theorem forwardAd {k c : ℕ} (hc : 0 < c) (hnc : ¬ Nat.Prime c) (hu : ∀ j < k, v j ≠ c)
    (hord : ∀ j < k, ¬ Nat.Prime (v j) → v j < c) : admissible (k+1) (records k).1 (records k).2 c := by
  have hj : jump (k+1) c = S (k+c) := by simp [jump, hnc, S]; ring
  refine ⟨hc, fun h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨j,hj',he⟩ := memV.mp h
    exact hu j hj' he
  · rw [hj]; dsimp [S]; omega
  · rw [hj, destMem]
    rintro ⟨j,hjk,he⟩
    by_cases hjp : Nat.Prime (v j)
    · have hh := (primeRule hjp).2
      omega
    · have hh := otherRule hjp
      have hlt := hord j hjk hjp
      omega
  · rw [hj]
    intro h
    have hh := pathLe h
    dsimp [S] at hh
    omega

theorem otherPrefix (k : ℕ) : ∀ i < k, ¬ Nat.Prime (v i) →
    ∀ c, 0 < c → ¬ Nat.Prime c → (∀ j < k, v j ≠ c) → v i < c := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hi hni c hc hnc hu
    have hu' : ∀ j < k, v j ≠ c := fun j hj => hu j (by omega)
    have hord := fun j hj hjp => ih j hj hjp c hc hnc hu'
    by_cases hik : i < k
    · exact hord i hik hni
    have hei : i = k := by omega
    subst i
    exact lt_of_le_of_ne (minimal (forwardAd hc hnc hu' hord)) (hu k (by omega))

theorem otherOrder {i j : ℕ} (h : i < j) (hi : ¬ Nat.Prime (v i)) (hj : ¬ Nat.Prime (v j)) : v i < v j :=
  otherPrefix j i h hi (v j) (posV j) hj (fun _ hl he => (Nat.ne_of_lt hl) (injectV he))

theorem cardBound {f : ℕ → ℕ} {s t : Finset ℕ} (hf : Set.InjOn f ↑s)
    (h : ∀ i ∈ s, f i ∈ t) : s.card ≤ t.card := by
  rw [← card_image_of_injOn hf]
  exact card_le_card (image_subset_iff.mpr h)

theorem cardFilter (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun i => ¬ p i)).card = s.card :=
  Finset.card_filter_add_card_filter_not p

theorem eventuallyAbove {f : ℕ → ℕ} (hf : Function.Injective f) (c : ℕ) :
    ∃ B : ℕ, ∀ i ≥ B, c ≤ f i := by
  induction c with
  | zero => exact ⟨0, fun i _ => Nat.zero_le _⟩
  | succ c ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : ∃ j, f j = c
    · obtain ⟨j,hj⟩ := h
      refine ⟨max B (j+1), fun i hi => ?_⟩
      have h₁ := hB i ((le_max_left ..).trans hi)
      have h₂ : i ≠ j := by have := (le_max_right B (j+1)).trans hi; omega
      have h₃ : f i ≠ c := fun he => h₂ (hf (he.trans hj.symm))
      omega
    · refine ⟨B, fun i hi => ?_⟩
      have h₁ := hB i hi
      have h₂ : f i ≠ c := fun he => h ⟨i,he⟩
      omega

theorem allOther {c : ℕ} (hc : 0 < c) (hnc : ¬ Nat.Prime c) : ∃ i, v i = c := by
  by_contra! h
  obtain ⟨B,hB⟩ := eventuallyAbove injectV (c+1)
  have ht : ∀ j < B, v j ≠ c := fun j _ => h j
  have hm := minimal (forwardAd hc hnc ht (fun j hj hp => otherPrefix B j hj hp c hc hnc ht))
  have := hB B le_rfl
  omega

theorem primeAd {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (hu : ∀ i < d+p, v i ≠ p) (hf : ∀ i < d+p, D i ≠ d)
    (hl : ¬ Path (d+p) (S d) (S (d+p))) : admissible (d+p+1) (records (d+p)).1 (records (d+p)).2 p := by
  have hj : jump (d+p+1) p = S d := by simp [jump, hp, S]; omega
  refine ⟨hp.pos, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i,hi,he⟩ := memV.mp h
    exact hu i hi he
  · rw [hj]; dsimp [S]; omega
  · rw [hj, destMem]
    rintro ⟨i,hi,he⟩
    exact hf i hi he
  · rwa [hj]

theorem forcedDest {p : ℕ} (hp : Nat.Prime p) (hu : ∀ i, v i ≠ p)
    (d : ℕ) (hd : 0 < d) (hvd : p < v d) (hve : p < v (d+p)) (hn : ¬ Nat.Prime (v d)) : ∃ i < d+p, D i = d := by
  by_contra! h
  have hl : ¬ Path (d+p) (S d) (S (d+p)) := by
    intro hP
    rcases hP.cases_head with he|⟨y,hy,hyp⟩
    · dsimp [S] at he; have := hp.pos; omega
    · have he := edgeValue (k := d+p) hy
      have hle := pathLe (k := d+p) hyp
      rw [he, ← castD, otherRule hn] at hle
      dsimp [S] at hle
      omega
  have hh := minimal (primeAd hd hp (fun i _ => hu i) h hl)
  omega

theorem primeSparse : ∃ N : ℕ, ∀ n ≥ N, 8 * n.primesLE.card ≤ n := by
  have h₁ := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  have h₂ := Real.tendsto_log_atTop.eventually_ge_atTop (8 * (Real.log 4 + 1) + 1)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h₁.and h₂)
  obtain ⟨N,hN⟩ := exists_nat_ge (max R 2)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hr : R ≤ (n : ℝ) := le_trans (le_max_left ..) (hN.trans hn')
  have hn2 : (2 : ℝ) ≤ n := le_trans (le_max_right ..) (hN.trans hn')
  obtain ⟨hu,hl⟩ := hR n hr
  simp only [Nat.floor_natCast] at hu
  have hpos := Real.log_pos (show 1 < (n : ℝ) by linarith)
  have hu' := (le_div_iff₀ hpos).mp hu
  have hc : 0 ≤ (n.primeCounting : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left (show 8 * (Real.log 4 + 1) ≤ Real.log (n : ℝ) by linarith) hc
  have hC : 0 < Real.log 4 + 1 := by have := Real.log_pos (show (1:ℝ)<4 by norm_num); linarith
  have hres : 8 * (n.primeCounting : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ hC
    nlinarith only [hm,hu']
  simpa using (show 8 * n.primeCounting ≤ n by exact_mod_cast hres)

theorem primeIndexCount {s : Finset ℕ} {n : ℕ} (hs : ∀ i ∈ s, i < n) :
    (s.filter (fun i => Nat.Prime (v i))).card ≤ n.primesLE.card := by
  apply cardBound injectV.injOn
  intro i hi
  obtain ⟨his,hip⟩ := mem_filter.mp hi
  exact Nat.mem_primesLE.mpr ⟨((primeRule hip).1.trans (hs i his)).le,hip⟩

theorem rightSize {i n : ℕ} (hin : i ≤ n) (hi : ¬ Nat.Prime (v i)) : i ≤ v i + n.primesLE.card := by
  let s := range i
  have hA := primeIndexCount (s := s) (n := n) (fun j hj => (mem_range.mp hj).trans_le hin)
  have hB : (s.filter (fun j => ¬ Nat.Prime (v j))).card ≤ v i := by
    have hh := cardBound injectV.injOn (s := s.filter (fun j => ¬ Nat.Prime (v j))) (t := range (v i)) (by
      intro j hj
      obtain ⟨hj',hjp⟩ := mem_filter.mp hj
      exact mem_range.mpr (otherOrder (mem_range.mp hj') hjp hi))
    simpa using hh
  have hc := cardFilter s (fun j => Nat.Prime (v j))
  have hsc : s.card = i := card_range _
  omega

theorem allPrime {p : ℕ} (hp : Nat.Prime p) : ∃ i, v i = p := by
  by_contra! hu
  obtain ⟨B,hB⟩ := eventuallyAbove injectV (p+1)
  obtain ⟨N,hN⟩ := primeSparse
  let b := B+1
  let t := b+p+N+1
  let n := 8*t
  have ht : b+p < t := by dsimp [t]; omega
  have hnt : t ≤ n := by dsimp [n]; omega
  have hπ : n.primesLE.card ≤ t := by
    have h := hN n (by dsimp [n,t]; omega)
    change 8 * n.primesLE.card ≤ 8*t at h
    omega
  let R := (Ico (5*t) n).filter (fun i => ¬ Nat.Prime (v i))
  have hR : 2*t ≤ R.card := by
    have hc := cardFilter (Ico (5*t) n) (fun i => Nat.Prime (v i))
    have hs := primeIndexCount (s := Ico (5*t) n) (n := n) (fun i hi => (mem_Ico.mp hi).2)
    have he : (Ico (5*t) n).card = 3*t := by simp only [Nat.card_Ico]; dsimp [n]; omega
    change _ + R.card = _ at hc
    omega
  let L := (Ico b (n-p)).filter (fun d => ¬ Nat.Prime (v d))
  have hL : n-p-b-t ≤ L.card := by
    have hc := cardFilter (Ico b (n-p)) (fun i => Nat.Prime (v i))
    have hs := primeIndexCount (s := Ico b (n-p)) (n := n) (fun i hi => by have := (mem_Ico.mp hi).2; omega)
    have he : (Ico b (n-p)).card = n-p-b := by simp [Nat.card_Ico, Nat.sub_sub]
    change _ + L.card = _ at hc
    omega
  let low := (range n).filter (fun i => D i < n)
  let high := (range n).filter (fun i => ¬ D i < n)
  have hl : L.card ≤ low.card := by
    rw [← card_image_of_injective low injectD]
    apply card_le_card
    intro d hd
    obtain ⟨hd',hdp⟩ := mem_filter.mp hd
    obtain ⟨hdb,hdn⟩ := mem_Ico.mp hd'
    have hdB : B ≤ d := by dsimp [b] at hdb; omega
    obtain ⟨i,hi,he⟩ := forcedDest hp hu d (by dsimp [b] at hdb; omega) (hB d hdB) (hB (d+p) (by omega)) hdp
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩
  have hr : R.card ≤ high.card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi',hip⟩ := mem_filter.mp hi
    obtain ⟨hil,hiu⟩ := mem_Ico.mp hi'
    have h1 := rightSize hiu.le hip
    have h2 := otherRule hip
    exact mem_filter.mpr ⟨mem_range.mpr hiu,by dsimp [n] at *; omega⟩
  have hc : low.card + high.card = n := (cardFilter (range n) (fun i => D i < n)).trans (card_range _)
  omega

theorem predSetup {d : ℕ} (hd : 0 < d) (hm : ∀ i, D i ≠ d) :
    ∃ B : ℕ, (∀ p, Nat.Prime p → B ≤ p → Nat.Prime (v (d+p)) → v (d+p) ≤ p) ∧
    Set.InjOn (fun p => p-v (d+p)) {p | Nat.Prime (v (d+p)) ∧ Nat.Prime p ∧ B ≤ p} ∧
    (∀ p q, Nat.Prime p → Nat.Prime q → B ≤ p → p < q →
      ¬ Nat.Prime (v (d+p)) → ¬ Nat.Prime (v (d+q)) → 2*p ≤ q) := by
  obtain ⟨B,hB⟩ := eventuallyAbove injectD (d+1)
  have hprior : ∀ p ≥ B, ∀ i < d+p, Nat.Prime (v i) → v i < p := by
    intro p hp i hi hip
    have ⟨h₁,h₂⟩ := primeRule hip
    by_cases h : B ≤ i
    · have := hB i h
      omega
    · omega
  have hleft : ∀ p ≥ B, Nat.Prime (v (d+p)) → v (d+p) ≤ p := by
    intro p hp h
    have hh := (primeRule h).2
    have := hB (d+p) (by omega)
    omega
  have hright : ∀ p, Nat.Prime p → B ≤ p → ¬ Nat.Prime (v (d+p)) → p < v (d+p) ∧ Path (d+p) (S d) (S (d+p)) := by
    intro p hp hb hnp
    have hu : ∀ i < d+p, v i ≠ p := by
      intro i hi he
      have h := hprior p hb i hi (he.symm ▸ hp)
      omega
    have hv : p < v (d+p) := by
      by_contra! h
      have hcard := cardBound injectV.injOn (s := range (d+p)) (t := range p) (by
        intro i hi
        have hi' := mem_range.mp hi
        apply mem_range.mpr
        by_cases hip : Nat.Prime (v i)
        · exact hprior p hb i hi' hip
        · exact (otherOrder hi' hip hnp).trans_le h)
      simp only [card_range] at hcard
      omega
    refine ⟨hv, by_contra fun hl => ?_⟩
    have hh := minimal (primeAd hd hp hu (fun i _ => hm i) hl)
    omega
  refine ⟨B,fun p _ => hleft p, ?_, ?_⟩
  · intro p hp q hq he
    have hp' : Nat.Prime (v (d+p)) ∧ Nat.Prime p ∧ B ≤ p := hp
    have hq' : Nat.Prime (v (d+q)) ∧ Nat.Prime q ∧ B ≤ q := hq
    have h₁ := (primeRule hp'.1).2
    have h₂ := (primeRule hq'.1).2
    have hh₁ := hleft p hp'.2.2 hp'.1
    have hh₂ := hleft q hq'.2.2 hq'.1
    change p-v (d+p) = q-v (d+q) at he
    have hh : D (d+p) = D (d+q) := by omega
    have := injectD hh
    omega
  · intro p q hp hq hb hpq hnp hnq
    obtain ⟨hv,hl⟩ := hright p hp hb hnp
    have hr := (hright q hq (by omega) hnq).2
    by_contra! h
    have he := otherRule hnp
    have hstep : (S (d+p), S (D (d+p))) ∈ (records (d+q)).2 :=
      memE.mpr ⟨d+p,by omega,rfl,castD _⟩
    have hP : Path (d+q) (S d) (S (D (d+p))) := (pathMono (k := d+p) (by omega) hl).tail hstep
    have hu := uniqueSink (k := d+q) (y := S (d+q)) (z := S (D (d+p))) le_rfl (by dsimp [S]; omega) hr hP
    dsimp [S] at hu
    omega

theorem sparseBlocks {s : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hb : ∀ p ∈ s, p ≤ m*m)
    (hgap : ∀ p ∈ s, ∀ q ∈ s, m ≤ p → p < q → p+m ≤ q) : s.card ≤ 2*m+1 := by
  let l := s.filter (fun p => p < m)
  let u := s.filter (fun p => ¬ p < m)
  have hl : l.card ≤ m := by
    simpa using card_le_card (show l ⊆ range m from fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hu : u.card ≤ m+1 := by
    have hmono : ∀ x ∈ u, ∀ y ∈ u, x < y → x/m < y/m := by
      intro x hx y hy hxy
      have hh := hgap x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (by have := (mem_filter.mp hx).2; omega) hxy
      have hh' := Nat.div_le_div_right (c := m) hh
      rw [Nat.add_div_right _ hm] at hh'
      omega
    have hh := cardBound (s := u) (t := range (m+1)) (f := fun p => p/m) (by
      intro p hp q hq he
      change p/m = q/m at he
      rcases lt_trichotomy p q with h|h|h
      · exact ((hmono p hp q hq h).ne he).elim
      · exact h
      · exact ((hmono q hq p hp h).ne he.symm).elim) (by
      intro p hp
      apply mem_range.mpr
      have h := Nat.div_le_div_right (c := m) (hb p (mem_filter.mp hp).1)
      rw [Nat.mul_div_cancel _ hm] at h
      omega)
    simpa using hh
  have he : l.card + u.card = s.card := cardFilter s _
  omega

theorem displacementBound {P G : Finset ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hG : G ⊆ P) (hb : ∀ p ∈ P, p ≤ x)
    (hi : Set.InjOn f ↑G) (hQ : ∀ p ∈ G, f p ∈ P) (hle : ∀ p ∈ G, f p ≤ p) :
    (∑ p ∈ G, (p - f p)) ≤ (P.card - G.card)*x := by
  let Q := G.image f
  have hQP : Q ⊆ P := image_subset_iff.mpr hQ
  have hc : Q.card = G.card := card_image_of_injOn hi
  have hcd : (P \ Q).card = P.card - G.card := by rw [card_sdiff_of_subset hQP, hc]
  have H : (∑ p ∈ G, (p-f p)) + (∑ q ∈ Q, q) = ∑ p ∈ G, p := by
    rw [show (∑ q ∈ Q, q) = ∑ p ∈ G, f p from sum_image hi, ← sum_add_distrib]
    exact sum_congr rfl (fun p hp => Nat.sub_add_cancel (hle p hp))
  have H' : (∑ p ∈ P \ Q, p) + (∑ q ∈ Q, q) = ∑ p ∈ P, p := sum_sdiff hQP
  have H'' := sum_le_sum_of_subset (f := id) hG
  have hu : (∑ p ∈ P \ Q, p) ≤ (P.card - G.card)*x := calc
    _ ≤ ∑ _p ∈ P \ Q, x := sum_le_sum (fun p hp => hb p (mem_sdiff.mp hp).1)
    _ = _ := by simp [hcd, Nat.mul_comm]
  dsimp [id] at H''
  omega

theorem largeGaps {G : Finset ℕ} {g : ℕ → ℕ} {y : ℕ} (hi : Set.InjOn g ↑G) :
    (G.card-y)*y ≤ ∑ p ∈ G, g p := by
  let l := G.filter (fun p => g p < y)
  let u := G.filter (fun p => ¬ g p < y)
  have hl : l.card ≤ y := by
    have h := cardBound (s := l) (t := range y) (f := g) (fun _ hp _ hq => hi (mem_filter.mp hp).1 (mem_filter.mp hq).1)
      (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
    simpa using h
  have he : l.card + u.card = G.card := cardFilter G _
  calc
    (G.card-y)*y ≤ u.card*y := Nat.mul_le_mul_right y (by omega)
    _ = ∑ _p ∈ u, y := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ u, g p := sum_le_sum (fun _ hp => by have := (mem_filter.mp hp).2; omega)
    _ ≤ ∑ p ∈ G, g p := sum_le_sum_of_subset (filter_subset _ _)

theorem primeDense : ∃ A : ℕ, 0 < A ∧ ∀ t : ℕ, A ≤ t → t^7 ≤ A * ((t^8).primesLE.card) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B,hB⟩ := exists_nat_ge (50 / Real.log 2)
  let A := B+2
  have ha : 50 ≤ (A : ℝ) * Real.log 2 := by
    have h := (div_le_iff₀ hlog).mp hB
    have h' : (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show B ≤ A by dsimp [A]; omega)
    exact h.trans (mul_le_mul_of_nonneg_right h' hlog.le)
  refine ⟨A, by dsimp [A]; omega, fun t ht => ?_⟩
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by dsimp [A] at ht; omega)
  have hn : (1 : ℝ) ≤ (t : ℝ)^8 := one_le_pow₀ htR
  have h1 := Chebyshev.theta_ge (t^8)
  have h2 := Chebyshev.theta_le_pi_mul_log (t^8)
  rw [Nat.cast_pow] at h1 h2
  rw [show (t : ℝ)^8 = ((t : ℝ)^4)^2 by ring, Real.sqrt_sq (by positivity)] at h1
  rw [show ((t : ℝ)^4)^2 = (t : ℝ)^8 by ring, Real.log_pow] at h1
  rw [Real.log_pow] at h2
  norm_num at h1 h2
  have hl := Real.log_le_self (show (0:ℝ) ≤ t by positivity)
  have hl2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have he : Real.log ((t : ℝ)^8 + 1) ≤ 1 + 8*t := calc
    _ ≤ Real.log (2 * (t : ℝ)^8) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + 8 * Real.log (t : ℝ) := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    _ ≤ _ := by linarith
  have hp1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 16*(t : ℝ)^4 by positivity)
  have hp2 : (t : ℝ)^5 ≤ (t : ℝ)^7 := pow_le_pow_right₀ htR (by norm_num)
  have hp3 : (t : ℝ) ≤ (t : ℝ)^7 := by simpa using (pow_le_pow_right₀ htR (show 1 ≤ (7:ℕ) by norm_num))
  have hp4 : (1 : ℝ) ≤ (t : ℝ)^7 := one_le_pow₀ htR
  have hra : (A : ℝ) ≤ t := by exact_mod_cast ht
  have hea := mul_le_mul_of_nonneg_right hra hlog.le
  have heb := mul_le_mul_of_nonneg_right (show 50 ≤ (t : ℝ) * Real.log 2 by linarith) (show 0 ≤ (t : ℝ)^7 by positivity)
  have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8 * ((t^8).primeCounting : ℝ) by positivity)
  have hlow : (t : ℝ)^8 * Real.log 2 ≤ 16 * (t : ℝ) * ((t^8).primeCounting : ℝ) := by
    linarith only [h1, h2, he, hp1, hp2, hp3, hp4, heb, hh]
  have hm := mul_le_mul_of_nonneg_right ha (show 0 ≤ (t : ℝ) * ((t^8).primeCounting : ℝ) by positivity)
  have hc : (t : ℝ)^7 ≤ (A : ℝ) * ((t^8).primeCounting : ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hlog (show 0 < (t : ℝ) by positivity))
    linarith only [hlow, hm, show 0 ≤ (t : ℝ) * ((t^8).primeCounting : ℝ) by positivity]
  simpa using (show t^7 ≤ A * (t^8).primeCounting by exact_mod_cast hc)

set_option maxHeartbeats 2000000 in
theorem noMatching {f : ℕ → ℕ} (hf : Function.Injective f) (B : ℕ)
    (hgood : ∀ p, Nat.Prime p → B ≤ p → Nat.Prime (f p) → f p ≤ p)
    (hgap : Set.InjOn (fun p => p-f p) {p | Nat.Prime (f p) ∧ Nat.Prime p ∧ B ≤ p})
    (hbad : ∀ p q, Nat.Prime p → Nat.Prime q → B ≤ p → p < q →
      ¬ Nat.Prime (f p) → ¬ Nat.Prime (f q) → 2*p ≤ q) : False := by
  obtain ⟨A,ha,hA⟩ := primeDense
  let t := A*(2*B+9)+A+2
  have hAt : A ≤ t := by dsimp [t]; omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  let X := t^8
  let P := X.primesLE
  let G := P.filter (fun p => B ≤ p ∧ Nat.Prime (f p))
  let E := P.filter (fun p => B ≤ p ∧ ¬ Nat.Prime (f p))
  have hE : E.card ≤ 2*t^4+1 := by
    apply sparseBlocks (m := t^4) (by positivity)
    · intro p hp
      have hp' := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
      exact hp'.trans (by dsimp [X]; ring_nf; exact le_rfl)
    · intro p hp q hq hm hpq
      obtain ⟨hp',hBp,hnp⟩ := mem_filter.mp hp
      obtain ⟨hq',_,hnq⟩ := mem_filter.mp hq
      have := hbad p q (Nat.mem_primesLE.mp hp').2 (Nat.mem_primesLE.mp hq').2 hBp hpq hnp hnq
      omega
  have hsmall : (P.filter (fun p => ¬ B ≤ p)).card ≤ B := by
    simpa using card_le_card (show P.filter (fun p => ¬ B ≤ p) ⊆ range B from fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega))
  have hPG : P.card - G.card ≤ B+2*t^4+1 := by
    have h1 := card_filter_add_card_filter_not (s := P) (fun p => B ≤ p)
    have h2 := card_filter_add_card_filter_not (s := P.filter (fun p => B ≤ p)) (fun p => Nat.Prime (f p))
    rw [filter_filter, filter_filter] at h2
    change G.card + E.card = _ at h2
    omega
  have hsum := displacementBound (P := P) (G := G) (f := f) (x := X) (filter_subset _ _)
    (fun p hp => (Nat.mem_primesLE.mp hp).1) hf.injOn (by
      intro p hp
      obtain ⟨hp',hb,hfp⟩ := mem_filter.mp hp
      obtain ⟨hpx,hpp⟩ := Nat.mem_primesLE.mp hp'
      exact Nat.mem_primesLE.mpr ⟨(hgood p hpp hb hfp).trans hpx,hfp⟩) (by
      intro p hp
      obtain ⟨hp',hb,hfp⟩ := mem_filter.mp hp
      exact hgood p (Nat.mem_primesLE.mp hp').2 hb hfp)
  have hlg := largeGaps (G := G) (g := fun p => p-f p) (y := t^6) (by
    apply hgap.mono
    intro p hp
    obtain ⟨hp',hb,hfp⟩ := mem_filter.mp (show p ∈ G from hp)
    exact ⟨hfp,(Nat.mem_primesLE.mp hp').2,hb⟩)
  have hX : X = t^2*t^6 := by dsimp [X]; ring
  have hmul : (G.card-t^6)*t^6 ≤ ((P.card-G.card)*t^2)*t^6 := by
    simpa only [hX, Nat.mul_assoc] using hlg.trans hsum
  have htpos : 0 < t^6 := pow_pos ht 6
  have hg := Nat.le_of_mul_le_mul_right hmul htpos
  have hgc : G.card ≤ t^6 + (B+2*t^4+1)*t^2 := by
    have := hg.trans (Nat.mul_le_mul_right (t^2) hPG)
    omega
  have hPC : P.card ≤ (2*B+8)*t^6 := by
    have hs : P.card ≤ G.card + (B+2*t^4+1) := by omega
    have h₄ : t^4 ≤ t^6 := pow_le_pow_right₀ ht (by norm_num)
    have h₂ : t^2 ≤ t^6 := pow_le_pow_right₀ ht (by norm_num)
    have h₁ : 1 ≤ t^6 := one_le_pow₀ ht
    have h₅ := Nat.mul_le_mul_left (B+1) h₂
    have h₃ := Nat.mul_le_mul_left (B+1) h₁
    nlinarith only [hs,hgc,h₄,h₂,h₁,h₅,h₃]
  have htPC := (hA t hAt).trans (Nat.mul_le_mul_left A hPC)
  rw [show t^7 = t*t^6 by ring, ← Nat.mul_assoc] at htPC
  have hcontr := Nat.le_of_mul_le_mul_right htPC htpos
  have hbig := Nat.mul_le_mul_left A (show 2*B+8 ≤ 2*B+9 by omega)
  dsimp [t] at hcontr
  omega

theorem allDest {d : ℕ} (hd : 0 < d) : ∃ i, D i = d := by
  by_contra! hm
  obtain ⟨B,hgood,hgap,hbad⟩ := predSetup hd hm
  exact noMatching (f := fun p => v (d+p)) (fun p q he => by have := injectV he; omega) B hgood hgap hbad

end OMA.A330154Proof

open OMA.A330154Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a330154.main := by
  constructor
  · intro n
    obtain ⟨i,hi⟩ : ∃ i, v i = (n : ℕ) := by
      by_cases h : Nat.Prime (n : ℕ)
      · exact allPrime h
      · exact allOther n.2 h
    refine ⟨⟨i+1,by omega⟩,Subtype.ext ?_⟩
    change ((a ⟨i+1,by omega⟩ : ℕ+) : ℕ) = (n : ℕ)
    simpa [a,v] using hi
  · intro n hn
    have h : (1 : ℕ) < (n : ℕ) := hn
    obtain ⟨i,hi⟩ := allDest (d := n.natPred) (by have := PNat.natPred_add_one n; omega)
    refine ⟨⟨i+1,by omega⟩,?_⟩
    have hh : J i = ((n : ℕ) : ℤ) := by
      rw [← castD, hi, S, ← Nat.cast_one, ← Nat.cast_add, PNat.natPred_add_one]
    simpa [J, a, v] using hh