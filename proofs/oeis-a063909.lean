import OMAStatements.S_oeis_a063909

-- All twenty Sequence Machine identities for A063909.
-- Standard elementary identities; no assertion of infinitude of these prime pairs.

namespace D7A063909
open OMA.S_oeis_a063909

lemma mem_below {P : ℕ → Prop} {x y : ℕ} :
    y ∈ OMA.S_oeis_a063909.below P x ↔ y < x ∧ P y := by
  classical
  simp [OMA.S_oeis_a063909.below]

lemma read_same (P : ℕ → Prop) (o : ℕ) : OMA.S_oeis_a063909.read P o o = OMA.S_oeis_a063909.read P 0 0 := by
  funext n x
  simp only [OMA.S_oeis_a063909.read, Nat.add_right_cancel_iff, Nat.add_zero]

lemma occurs_read (P : ℕ → Prop) (o : ℕ) (x : ℕ) : OMA.S_oeis_a063909.occurs (OMA.S_oeis_a063909.read P o o) x ↔ P x := by
  simp only [OMA.S_oeis_a063909.occurs, OMA.S_oeis_a063909.read, Nat.add_right_cancel_iff]
  exact ⟨fun h => h.choose_spec.1, fun hx => ⟨(OMA.S_oeis_a063909.below P x).card, hx, rfl⟩⟩

lemma occurs_map (f : ℕ → ℕ) (S : OMA.S_oeis_a063909.Stream) (x : ℕ) :
    OMA.S_oeis_a063909.occurs (OMA.S_oeis_a063909.mapValues f S) x ↔ ∃ y, OMA.S_oeis_a063909.occurs S y ∧ f y = x := by
  simp only [OMA.S_oeis_a063909.occurs, OMA.S_oeis_a063909.mapValues]
  aesop

lemma below_card {P Q : ℕ → Prop} {f : ℕ → ℕ}
    (hP : ∀ x, P x → Q (f x)) (hf : StrictMonoOn f {x | P x})
    (hQ : ∀ y, Q y → ∃ x, P x ∧ f x = y) {x : ℕ} (hx : P x) :
    (OMA.S_oeis_a063909.below P x).card = (OMA.S_oeis_a063909.below Q (f x)).card := by
  classical
  apply Finset.card_bij (fun y _ => f y)
  · intro y hy
    obtain ⟨hyx, hy⟩ := mem_below.mp hy
    exact mem_below.mpr ⟨hf hy hx hyx, hP y hy⟩
  · intro y hy z hz heq
    exact hf.injOn (mem_below.mp hy).2 (mem_below.mp hz).2 heq
  · intro z hz
    obtain ⟨hzx, hz⟩ := mem_below.mp hz
    obtain ⟨y, hy, rfl⟩ := hQ z hz
    refine ⟨y, mem_below.mpr ⟨?_, hy⟩, rfl⟩
    by_contra hyx
    have hh : f x ≤ f y := hf.monotoneOn hx hy (by omega)
    omega

lemma rank_map {P Q : ℕ → Prop} {f : ℕ → ℕ}
    (hP : ∀ x, P x → Q (f x)) (hf : StrictMonoOn f {x | P x})
    (hQ : ∀ y, Q y → ∃ x, P x ∧ f x = y) :
    OMA.S_oeis_a063909.read Q 0 0 = OMA.S_oeis_a063909.mapValues f (OMA.S_oeis_a063909.read P 0 0) := by
  funext n y
  apply propext
  simp only [OMA.S_oeis_a063909.read, OMA.S_oeis_a063909.mapValues, Nat.add_zero]
  constructor
  · rintro ⟨hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := hQ y hy
    exact ⟨x, ⟨hx, hn.trans (below_card hP hf hQ hx).symm⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨hP x hx, hn.trans (below_card hP hf hQ hx)⟩

lemma target_ge {p : ℕ} (h : OMA.S_oeis_a063909.target p) : 5 ≤ p := by
  by_contra hp
  have : p ≤ 4 := by omega
  interval_cases p <;> norm_num [OMA.S_oeis_a063909.target] at h

lemma target_odd {p : ℕ} (h : OMA.S_oeis_a063909.target p) : p % 2 = 1 := by
  have hp := target_ge h
  rcases h.1.eq_two_or_odd with hh | hh
  · omega
  · exact hh

lemma target_mod3 {p : ℕ} (h : OMA.S_oeis_a063909.target p) : p % 3 = 2 := by
  have hp := target_ge h
  have hq := h.2.two_le
  have hnotp : p % 3 ≠ 0 := by
    intro heq
    have he := (Nat.dvd_prime h.1).mp (Nat.dvd_of_mod_eq_zero heq)
    omega
  have hnotq : (2*p-5) % 3 ≠ 0 := by
    intro heq
    have he := (Nat.dvd_prime h.2).mp (Nat.dvd_of_mod_eq_zero heq)
    omega
  omega

lemma target_mod6 {p : ℕ} (h : OMA.S_oeis_a063909.target p) : p % 6 = 5 := by
  have := target_odd h
  have := target_mod3 h
  omega

lemma target_mod7 {p : ℕ} (h : OMA.S_oeis_a063909.target p) : p % 7 ≠ 6 := by
  intro heq
  have hp := target_ge h
  have ho := target_odd h
  have he : 7 ∣ 2*p-5 := Nat.dvd_of_mod_eq_zero (by omega)
  have hh := (Nat.dvd_prime h.2).mp he
  omega



lemma cube_of_target {p : ℕ} (h : OMA.S_oeis_a063909.target p) (a : ℕ) : OMA.S_oeis_a063909.cubePrimes a p := by
  haveI : Fact p.Prime := ⟨h.1⟩
  refine ⟨h.1, ?_⟩
  by_cases ha : (a : ZMod p) = 0
  · exact ⟨0, by simp [ha]⟩
  · have hc : (Nat.card (ZMod p)ˣ).Coprime 3 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
      apply Nat.Coprime.symm
      apply (Nat.prime_three.coprime_iff_not_dvd).mpr
      have hp := target_ge h
      have hm := target_mod3 h
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    obtain ⟨x, hx⟩ := hc.pow_left_bijective.surjective (Units.mk0 (a : ZMod p) ha)
    exact ⟨x.val, by simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hx⟩

lemma first : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.mapValues (fun q => (q+5)/2) (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a145471 1 1) := by
  rw [read_same]
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = _
  rw [read_same]
  apply rank_map
  · intro q h
    rcases h with ⟨hq, p, hpq, hp⟩
    have he : (q+5)/2 = p := by omega
    refine ⟨he ▸ hp, ?_⟩
    have hh : 2*((q+5)/2)-5 = q := by omega
    simpa only [hh] using hq
  · intro q hq r hr hqr
    rcases hq with ⟨_, p, hp, _⟩
    rcases hr with ⟨_, t, ht, _⟩
    dsimp
    omega
  · intro p hp
    have hh := target_ge hp
    refine ⟨2*p-5, ⟨hp.2, p, by omega, hp.1⟩, ?_⟩
    omega

lemma second : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.mapValues (fun k => 6*k+5) (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a145487 1 1) := by
  rw [read_same]
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = _
  rw [read_same]
  apply rank_map
  · intro k hk
    refine ⟨hk.1, ?_⟩
    have he : 2*(6*k+5)-5 = 12*k+5 := by omega
    simpa only [he] using hk.2
  · intro k _ l _ hkl
    dsimp
    omega
  · intro p hp
    have hm := target_mod6 hp
    have he : 6*(p/6)+5 = p := by omega
    refine ⟨p/6, ⟨by simpa only [he] using hp.1, ?_⟩, he⟩
    have he' : 12*(p/6)+5 = 2*p-5 := by omega
    simpa only [he'] using hp.2

lemma rank_ext {P Q : ℕ → Prop} (h : ∀ x, P x ↔ Q x) :
    OMA.S_oeis_a063909.read P 0 0 = OMA.S_oeis_a063909.read Q 0 0 := by
  have he : P = Q := funext (fun x => propext (h x))
  rw [he]

lemma third : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.selectPrimes OMA.S_oeis_a063909.oddInput := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [OMA.S_oeis_a063909.oddInput, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ p.Prime ∧ p % 2 = 1 ∧ (2*p-5).Prime
  exact ⟨fun h => ⟨h.1, target_odd h, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

lemma fourth : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.selectPrimes (OMA.S_oeis_a063909.mapValues (fun u => u+2) (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a119681 1 1)) := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [occurs_map, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ p.Prime ∧ ∃ u, (u % 2 = 1 ∧ (2*u-1).Prime) ∧ u+2=p
  constructor
  · intro h
    have hg := target_ge h
    have ho := target_odd h
    refine ⟨h.1, p-2, ⟨by omega, ?_⟩, by omega⟩
    have he : 2*(p-2)-1=2*p-5 := by omega
    simpa only [he] using h.2
  · rintro ⟨hp, u, ⟨hu, hq⟩, he⟩
    refine ⟨hp, ?_⟩
    have hh : 2*p-5=2*u-1 := by omega
    simpa only [hh] using hq

lemma fifth : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.selectPrimes (OMA.S_oeis_a063909.mapValues (fun k => 2*k+3) (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a005098 1 1)) := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [occurs_map, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ p.Prime ∧ ∃ k, (4*k+1).Prime ∧ 2*k+3=p
  constructor
  · intro h
    have hg := target_ge h
    have ho := target_odd h
    refine ⟨h.1, (p-3)/2, ?_, by omega⟩
    have he : 4*((p-3)/2)+1=2*p-5 := by omega
    simpa only [he] using h.2
  · rintro ⟨hp, k, hq, he⟩
    refine ⟨hp, ?_⟩
    have hh : 2*p-5=4*k+1 := by omega
    simpa only [hh] using hq

lemma sixth : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.selectPrimes (OMA.S_oeis_a063909.mapValues (fun q => (q+5)/2) (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a002144 1 1)) := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [occurs_map, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ p.Prime ∧ ∃ q, (q.Prime ∧ q % 4 = 1) ∧ (q+5)/2=p
  constructor
  · intro h
    have hg := target_ge h
    have ho := target_odd h
    exact ⟨h.1, 2*p-5, ⟨h.2, by omega⟩, by omega⟩
  · rintro ⟨hp, q, ⟨hq, hm⟩, he⟩
    refine ⟨hp, ?_⟩
    have hh : 2*p-5=q := by omega
    simpa only [hh] using hq

lemma seventh : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.intersect OMA.S_oeis_a063909.oddInput (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a042988 0 0) := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [OMA.S_oeis_a063909.oddInput, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ (p % 2 = 1 ∧ (2*p-5).Prime) ∧ p.Prime ∧ p % 7 ≠ 6
  exact ⟨fun h => ⟨⟨target_odd h, h.2⟩, h.1, target_mod7 h⟩,
    fun h => ⟨h.2.1, h.1.2⟩⟩

lemma eighth : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.intersect (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a003627 1 1) OMA.S_oeis_a063909.oddInput := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [OMA.S_oeis_a063909.oddInput, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ (p.Prime ∧ p % 3 = 2) ∧ p % 2 = 1 ∧ (2*p-5).Prime
  exact ⟨fun h => ⟨⟨h.1, target_mod3 h⟩, target_odd h, h.2⟩,
    fun h => ⟨h.1.1, h.2.2⟩⟩

lemma ninth : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.intersect (OMA.S_oeis_a063909.read OMA.S_oeis_a063909.a007528 1 1) OMA.S_oeis_a063909.oddInput := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [OMA.S_oeis_a063909.oddInput, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ (p.Prime ∧ p % 6 = 5) ∧ p % 2 = 1 ∧ (2*p-5).Prime
  exact ⟨fun h => ⟨⟨h.1, target_mod6 h⟩, target_odd h, h.2⟩,
    fun h => ⟨h.1.1, h.2.2⟩⟩

lemma tenth (a : ℕ) : OMA.S_oeis_a063909.A = OMA.S_oeis_a063909.intersect (OMA.S_oeis_a063909.read (OMA.S_oeis_a063909.cubePrimes a) 1 1) OMA.S_oeis_a063909.oddInput := by
  change OMA.S_oeis_a063909.read OMA.S_oeis_a063909.target 1 1 = OMA.S_oeis_a063909.read _ 0 0
  rw [read_same]
  apply rank_ext
  intro p
  simp only [OMA.S_oeis_a063909.oddInput, occurs_read]
  change OMA.S_oeis_a063909.target p ↔ OMA.S_oeis_a063909.cubePrimes a p ∧ p % 2 = 1 ∧ (2*p-5).Prime
  exact ⟨fun h => ⟨cube_of_target h a, target_odd h, h.2⟩,
    fun h => ⟨h.1.1, h.2.2⟩⟩

lemma whole : OMA.S_oeis_a063909.Statement :=
  ⟨first, second, third, fourth, fifth, sixth, seventh, eighth, ninth,
    fun a _ => tenth a⟩
end D7A063909

theorem OMA.solution : type_of% @OMA.S_oeis_a063909.main :=
  D7A063909.whole
