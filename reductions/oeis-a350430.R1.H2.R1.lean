import OMAReductions.R_oeis_a350430_R1

/-!
This reduction formalizes the classical local constraints on sixth powers at
2, 3 and 7, and their effect on the exact number of unordered representations.
See Lander, Parkin and Selfridge, "A Survey of Equal Sums of Like Powers"
(1967), section 6. Credit for the catalog reduction: @SebasBlackburn.
-/
namespace OMA.R_oeis_a350430_R1_H2_R1
open OMA.S_oeis_a350430

private lemma mem_ways {N : ℕ} {s : Finset ℕ} :
    s ∈ ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6) ↔
      s ⊆ Finset.Icc 1 N ∧ s.card = 6 ∧ ∑ x ∈ s, x ^ 6 = N ^ 6 := by
  simp [Finset.mem_powersetCard, and_assoc]

/-- The indicators of the terms prime to p count the sixth-power residues. -/
private lemma count_mod {p m : ℕ}
    (hr : ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m]) (s : Finset ℕ) :
    (∑ x ∈ s, x^6) ≡ (s.filter fun x => ¬p ∣ x).card [MOD m] := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hv : p ∣ a <;> simpa [hv, ha, Finset.mem_filter, add_comm] using (hr a).add ih

private lemma local_residue (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    ∃ m : ℕ, 6 < m ∧ ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m] := by
  rcases hp with rfl | rfl | rfl
  · refine ⟨8, by decide, fun x => ?_⟩
    have h : ∀ a : Fin 8, a.val^6 % 8 = if 2 ∣ a.val then 0 else 1 := by decide
    have hs := h ⟨x%8, Nat.mod_lt _ (by decide)⟩
    have hd : 2 ∣ x%8 ↔ 2 ∣ x := by omega
    by_cases hv : 2 ∣ x <;> simpa [Nat.ModEq, Nat.pow_mod, hd, hv] using hs
  · refine ⟨9, by decide, fun x => ?_⟩
    have h : ∀ a : Fin 9, a.val^6 % 9 = if 3 ∣ a.val then 0 else 1 := by decide
    have hs := h ⟨x%9, Nat.mod_lt _ (by decide)⟩
    have hd : 3 ∣ x%9 ↔ 3 ∣ x := by omega
    by_cases hv : 3 ∣ x <;> simpa [Nat.ModEq, Nat.pow_mod, hd, hv] using hs
  · refine ⟨7, by decide, fun x => ?_⟩
    have h : ∀ a : Fin 7, a.val^6 % 7 = if 7 ∣ a.val then 0 else 1 := by decide
    have hs := h ⟨x%7, Nat.mod_lt _ (by decide)⟩
    have hd : 7 ∣ x%7 ↔ 7 ∣ x := by omega
    by_cases hv : 7 ∣ x <;> simpa [Nat.ModEq, Nat.pow_mod, hd, hv] using hs

theorem sixth_unit_count {s : Finset ℕ} {N p : ℕ} (hs : s.card = 6)
    (he : ∑ x ∈ s, x^6 = N^6) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    (s.filter fun x => ¬p ∣ x).card = if p ∣ N then 0 else 1 := by
  obtain ⟨m, hm, hr⟩ := local_residue p hp
  have h := count_mod hr s
  rw [he] at h
  have b := Finset.card_filter_le s (fun x => ¬ p ∣ x)
  exact (h.symm.trans (hr N)).eq_of_lt_of_lt (by omega) (by split <;> omega)

private lemma dilation (p : ℕ) (hp : 0 < p) : Function.Injective (fun x : ℕ => p*x) := by
  intro a b h; exact Nat.eq_of_mul_eq_mul_left hp h

private lemma scale_ways {p N : ℕ} (hp : 0 < p) (s : Finset ℕ) :
    s.image (fun x => p*x) ∈ ((Finset.Icc 1 (p*N)).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = (p*N) ^ 6)
      ↔ s ∈ ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6) := by
  rw [mem_ways, mem_ways, Finset.card_image_of_injective _ (dilation p hp),
    Finset.sum_image (fun i _ j _ h => dilation p hp h)]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  have hs : s.image (fun x => p*x) ⊆ Finset.Icc 1 (p*N) ↔ s ⊆ Finset.Icc 1 N := by
    rw [Finset.image_subset_iff]
    change (∀ x ∈ s, p*x ∈ Finset.Icc 1 (p*N)) ↔ (∀ x ∈ s, x ∈ Finset.Icc 1 N)
    simp [Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.mul_le_mul_left_iff hp, hp.ne']
  simp [hs, hp.ne']

/-- If each representation has all its bases divisible by p, division by p is onto. -/
private theorem reps_scale_of_common {p N : ℕ} (hpos : 0 < p)
    (all : ∀ s ∈ ((Finset.Icc 1 (p*N)).powersetCard 6).filter
      (fun a => ∑ x ∈ a, x^6 = (p*N)^6), ∀ x ∈ s, p ∣ x) :
    reps (p*N) = reps N := by
  let ways (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6)
  change (ways (p*N)).card = (ways N).card
  have hw : ways (p*N) = (ways N).image (fun s => s.image (fun x => p*x)) := by
    ext s
    constructor
    · intro hs
      have h {x : ℕ} (hx : x ∈ s) := all s hs x hx
      let u := s.image (fun x => x/p)
      have hinv : u.image (fun x => p*x) = s := by
        ext x
        simp only [u, Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (h hz)]
        · intro hx
          exact ⟨x/p, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (h hx)⟩
      exact Finset.mem_image.mpr ⟨u, (scale_ways hpos u).mp (hinv ▸ hs), hinv⟩
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact (scale_ways hpos u).mpr hu
  rw [hw, Finset.card_image_of_injective _ (Finset.image_injective (dilation p hpos))]

/-- Removing a factor 2, 3, or 7 preserves the exact count. -/
theorem reps_scale (p N : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    reps (p*N) = reps N := by
  apply reps_scale_of_common (by omega)
  intro s hs x hx
  obtain ⟨_, hc, he⟩ := mem_ways.mp hs
  have h := sixth_unit_count hc he hp
  simp only [dvd_mul_right, if_true, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, not_not] at h
  exact h hx

/-- Scaling the six summands always gives distinct representations of the larger base. -/
theorem reps_dvd_le {d N : ℕ} (hN : 0 < N) (hd : d ∣ N) : reps d ≤ reps N := by
  obtain ⟨p, rfl⟩ := hd
  have hp : 0 < p := Nat.pos_of_mul_pos_left hN
  rw [Nat.mul_comm d p]
  let ways (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter
    (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6)
  change (ways d).card ≤ (ways (p*d)).card
  have inj := Finset.image_injective (dilation p hp)
  rw [← Finset.card_image_of_injective (ways d) inj]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  exact (scale_ways hp u).mpr hu

/-- Every positive base has the same representation count as its factor coprime to 42. -/
theorem reps_core (N : ℕ) (hn : 0 < N) :
    ∃ a b c u : ℕ, N = 2^a*3^b*7^c*u ∧ u.Coprime 42 ∧ reps N = reps u := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    have divide (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) (hd : p ∣ n) :
        ∃ a b c u : ℕ, n = 2^a*3^b*7^c*u ∧ u.Coprime 42 ∧ reps n = reps u := by
      obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt : m < p*m := by
        calc m = 1*m := by simp
             _ < p*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
      obtain ⟨a,b,c,u,e,hu,hr⟩ := ih m hlt hm
      have eq := (reps_scale p m hp).trans hr
      rcases hp with rfl | rfl | rfl
      · exact ⟨a+1,b,c,u, by rw [e, pow_succ]; ring, hu, eq⟩
      · exact ⟨a,b+1,c,u, by rw [e, pow_succ]; ring, hu, eq⟩
      · exact ⟨a,b,c+1,u, by rw [e, pow_succ]; ring, hu, eq⟩
    by_cases h2 : 2 ∣ n
    · exact divide 2 (Or.inl rfl) h2
    by_cases h3 : 3 ∣ n
    · exact divide 3 (Or.inr (Or.inl rfl)) h3
    by_cases h7 : 7 ∣ n
    · exact divide 7 (Or.inr (Or.inr rfl)) h7
    refine ⟨0,0,0,n,by simp, ?_,rfl⟩
    rw [show 42 = 2*3*7 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm⟩,
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm⟩

private theorem residue13 (x : ℕ) :
    x^6 % 13 = 0 ∧ 13 ∣ x ∨ x^6 % 13 = 1 ∧ ¬13 ∣ x ∨ x^6 % 13 = 12 ∧ ¬13 ∣ x := by
  have small : ∀ a : Fin 13, a.val^6 % 13 = 0 ∧ a.val = 0 ∨
      a.val^6 % 13 = 1 ∧ a.val ≠ 0 ∨ a.val^6 % 13 = 12 ∧ a.val ≠ 0 := by decide
  simpa only [Nat.pow_mod, Nat.mod_mod, Nat.dvd_iff_mod_eq_zero] using small ⟨x%13, by omega⟩

/-- The number of bases divisible by 13 is odd exactly when N is a unit modulo 13. -/
theorem thirteen_parity {N : ℕ} {s : Finset ℕ} (hs : s.card = 6)
    (he : ∑ x ∈ s, x^6 = N^6) :
    (s.filter fun x => 13 ∣ x).card % 2 = if 13 ∣ N then 0 else 1 := by
  let f (x : ℕ) := if 13 ∣ x then 1 else if x^6 % 13 = 1 then 2 else 0
  have step (x : ℕ) : x^6+1 ≡ f x [MOD 13] := by
    rcases residue13 x with ⟨hr,hd⟩|⟨hr,hd⟩|⟨hr,hd⟩ <;>
      simp [Nat.ModEq, f, hd, Nat.add_mod, hr]
  have evenStep (x : ℕ) : f x ≡ (if 13 ∣ x then 1 else 0) [MOD 2] := by
    by_cases hd : 13 ∣ x <;> by_cases hu : x^6 % 13 = 1 <;> simp [Nat.ModEq,f,hd,hu]
  have sum_mod (t : Finset ℕ) : (∑ x ∈ t, (x^6+1)) ≡ (∑ x ∈ t, f x) [MOD 13] ∧
      (∑ x ∈ t, f x) ≡ (t.filter fun x => 13 ∣ x).card [MOD 2] := by
    induction t using Finset.induction_on with
    | empty => exact ⟨rfl,rfl⟩
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, Finset.filter_insert]
      refine ⟨(step a).add ih.1, ?_⟩
      by_cases hd : 13 ∣ a <;> simpa [hd, ha, Finset.mem_filter, add_comm] using (evenStep a).add ih.2
  have e := (sum_mod s).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, he, hs] at e
  have cap : ∑ x ∈ s, f x ≤ 12 := by
    calc
      _ ≤ ∑ _x ∈ s, 2 := Finset.sum_le_sum fun x _ => by
        dsimp [f]; split <;> (try split) <;> omega
      _ = 12 := by simp [hs]
  have even := (sum_mod s).2
  change _ % 13 = _ % 13 at e
  change _ % 2 = _ % 2 at even
  rcases residue13 N with ⟨hr,hd⟩|⟨hr,hd⟩|⟨hr,hd⟩ <;>
    rw [Nat.add_mod, hr] at e <;> simp [hd] <;> omega

/-- Pearson's six distinct summands give at least one representation.
Source: John Pearson, Zenodo record 24809896 (December 2026). -/
theorem pearson_representation : 0 < reps 32673727 := by
  apply Finset.card_pos.mpr
  let s : Finset ℕ := {10874440,14329791,16860816,17333484,21743400,31884216}
  refine ⟨s, mem_ways.mpr ⟨?_, ?_, ?_⟩⟩
  · dsimp only [s]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc]
    decide
  · decide
  · decide

/-- The least common denominator of the normalized summands of all representations
divides N and preserves the exact number of representations. -/
theorem denominator_lcm (N : ℕ) (hN : 0 < N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    let L := W.lcm (fun s => s.lcm (fun x => N / N.gcd x))
    L ∣ N ∧ reps L = reps N := by
  dsimp only
  let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
  let L := W.lcm (fun s => s.lcm (fun x => N / N.gcd x))
  have hL : L ∣ N := Finset.lcm_dvd (fun s _ => Finset.lcm_dvd fun x _ =>
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N x))
  have hpL : 0 < L := Nat.pos_of_dvd_of_pos hL hN
  let p := N / L
  have eq : p*L = N := Nat.div_mul_cancel hL
  have hp : 0 < p := by
    apply Nat.pos_of_mul_pos_right (eq ▸ hN)
  refine ⟨hL, ?_⟩
  change reps L = reps N
  rw [←eq]
  apply (reps_scale_of_common hp ?_).symm
  intro s hs x hx
  rw [eq] at hs
  have dsum : N / N.gcd x ∣ s.lcm (fun y => N / N.gcd y) :=
    Finset.dvd_lcm (f := fun y => N / N.gcd y) hx
  have drep : s.lcm (fun y => N / N.gcd y) ∣ L :=
    Finset.dvd_lcm (f := fun t : Finset ℕ => t.lcm (fun y => N / N.gcd y)) (show s ∈ W from hs)
  have dx := dsum.trans drep
  have gn := Nat.gcd_dvd_left N x
  have gp := Nat.pos_of_dvd_of_pos gn hN
  have d1 := (Nat.div_dvd_iff_dvd_mul gn gp).mp dx
  have d2 : p ∣ N.gcd x := by
    apply (Nat.div_dvd_iff_dvd_mul hL hpL).mpr
    simpa [Nat.mul_comm] using d1
  exact d2.trans (Nat.gcd_dvd_right N x)

/-- In particular, any minimum for a prescribed representation count is the LCM of
the denominators of its representations, each already in lowest terms. -/
theorem lcm_of_least {c N : ℕ} (hN : 0 < N) (least : IsLeast {m : ℕ | reps m = c} N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    W.lcm (fun s => s.lcm (fun x => N / N.gcd x)) = N := by
  dsimp only
  obtain ⟨hd, he⟩ := denominator_lcm N hN
  exact Nat.le_antisymm (Nat.le_of_dvd hN hd) (least.2 (he.trans least.1))

/-- The LCM attached to one representation is its base after dividing by the
common factor of the base and its summands. -/
theorem primitive_base (N : ℕ) (hN : 0 < N) (s : Finset ℕ) :
    s.lcm (fun x => N / N.gcd x) = N / N.gcd (s.gcd id) := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.div_self hN]
  | @insert x s hx ih =>
    rw [Finset.lcm_insert, Finset.gcd_insert, ih]
    change (N / N.gcd x).lcm (N / N.gcd (s.gcd id)) = N / N.gcd (x.gcd (s.gcd id))
    rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left N x) (Nat.gcd_dvd_left N _)]
    simp [Nat.gcd_left_comm, Nat.gcd_comm]

/-- The least base with exactly six representations is the LCM of their six
primitive bases. -/
theorem six_primitive_bases {N : ℕ} (hN : 0 < N) (least : IsLeast {m : ℕ | reps m = 6} N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    W.card = 6 ∧ W.lcm (fun s => N / N.gcd (s.gcd id)) = N := by
  dsimp only
  refine ⟨least.1, ?_⟩
  simpa only [primitive_base N hN] using lcm_of_least hN least

private theorem gcd_scale (p : ℕ) (s : Finset ℕ) :
    (s.image (fun x => p*x)).gcd id = p * s.gcd id := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.image_insert, Finset.gcd_insert, ih, Finset.gcd_insert]
    exact Nat.gcd_mul_left p x (s.gcd id)

private theorem primitive_fiber (p n : ℕ) (hp : 0 < p) :
    let W (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter
      (fun u => ∑ x ∈ u, x ^ 6 = N ^ 6)
    ((W (p*n)).filter (fun s => (p*n).gcd (s.gcd id) = p)) =
      ((W n).filter (fun s => n.gcd (s.gcd id) = 1)).image
        (fun s => s.image (fun x => p*x)) := by
  dsimp only
  ext s
  constructor
  · intro hs
    obtain ⟨hrep, hcommon⟩ := Finset.mem_filter.mp hs
    have all {x : ℕ} (hx : x ∈ s) : p ∣ x := by
      have h := Nat.gcd_dvd_right (p*n) (s.gcd id)
      rw [hcommon] at h
      exact h.trans (Finset.gcd_dvd (f := id) hx)
    let u := s.image (fun x => x/p)
    have hinv : u.image (fun x => p*x) = s := by
      ext x
      simp only [u, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rwa [Nat.mul_div_cancel' (all hz)]
      · intro hx
        exact ⟨x/p, ⟨x,hx,rfl⟩, Nat.mul_div_cancel' (all hx)⟩
    have h := gcd_scale p u
    rw [hinv] at h
    rw [h, Nat.gcd_mul_left] at hcommon
    have h1 : n.gcd (u.gcd id) = 1 :=
      Nat.eq_of_mul_eq_mul_left hp (by simpa using hcommon)
    exact Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨(scale_ways hp u).mp (hinv ▸ hrep), h1⟩, hinv⟩
  · intro hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hrep, hgcd⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(scale_ways hp u).mpr hrep, ?_⟩
    rw [gcd_scale, Nat.gcd_mul_left, hgcd, mul_one]

/-- Each representation has a unique primitive representation at a divisor of N. -/
theorem reps_primitive_divisor_sum (N : ℕ) (hN : 0 < N) :
    let W (n : ℕ) := ((Finset.Icc 1 n).powersetCard 6).filter
      (fun s => ∑ x ∈ s, x^6 = n^6)
    reps N = ∑ d ∈ N.divisors, ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card := by
  let W (n : ℕ) := ((Finset.Icc 1 n).powersetCard 6).filter
    (fun s => ∑ x ∈ s, x^6 = n^6)
  let prim (d : ℕ) := ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card
  change (W N).card = ∑ d ∈ N.divisors, prim d
  have maps : (W N : Set (Finset ℕ)).MapsTo (fun s => N.gcd (s.gcd id)) (↑N.divisors) :=
    fun s _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hN.ne'⟩
  rw [Finset.card_eq_sum_card_fiberwise maps, ← Nat.sum_div_divisors N prim]
  apply Finset.sum_congr rfl
  intro p hpd
  obtain ⟨hpN,_⟩ := Nat.mem_divisors.mp hpd
  have hp := Nat.pos_of_dvd_of_pos hpN hN
  have e : p*(N/p) = N := Nat.mul_div_cancel' hpN
  have hf := primitive_fiber p (N/p) hp
  dsimp only at hf
  rw [e] at hf
  change ((W N).filter (fun s => N.gcd (s.gcd id) = p)) =
    (((W (N/p)).filter (fun s => (N/p).gcd (s.gcd id) = 1)).image
      (fun s => s.image (fun x => p*x))) at hf
  rw [hf, Finset.card_image_of_injective _ (Finset.image_injective (dilation p hp))]

/-- The least base with exactly six representations has a coprime core equal to
itself. Every proper divisor has at most five representations. -/
theorem least_counterexample (h : ∃ N : ℕ, reps N = 6) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime 42 ∧ reps N = 6 ∧
      ∀ d : ℕ, d ∣ N → d < N → reps d ≤ 5 := by
  classical
  let N := Nat.find h
  have he : reps N = 6 := Nat.find_spec h
  have hn : 0 < N := by
    by_contra! hN
    have hz := OMA.R_oeis_a350430_R1.reps_eq_zero_of_lt N (by omega)
    omega
  obtain ⟨a,b,c,u,e,hu,hr⟩ := reps_core N hn
  have hud : u ∣ N := ⟨2^a*3^b*7^c, by rw [e, Nat.mul_comm u]⟩
  have hle := Nat.le_of_dvd hn hud
  have hge : N ≤ u := Nat.find_min' h (hr.symm.trans he)
  have hnu := Nat.le_antisymm hge hle
  refine ⟨N, hn, hnu ▸ hu, he, ?_⟩
  intro d hd hlt
  have hbound := reps_dvd_le hn hd
  have hne : reps d ≠ 6 := Nat.find_min h hlt
  omega

private lemma strict_base {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Finset.Icc 1 N)
    (hc : s.card = 6) (he : ∑ t ∈ s, t^6 = N^6) (x : ℕ) (hx : x ∈ s) : x < N := by
  have hxn := (Finset.mem_Icc.mp (hs hx)).2
  obtain ⟨y, hy, hne⟩ := s.exists_mem_ne (by omega) x
  have hypos := (Finset.mem_Icc.mp (hs hy)).1
  have hy' := Finset.single_le_sum (f := fun t : ℕ => t^6) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hne,hy⟩)
  have hsum := Finset.sum_erase_add s (fun t : ℕ => t^6) hx
  have hy6 : 0 < y^6 := pow_pos hypos 6
  by_contra! h
  obtain rfl : x = N := by omega
  omega

/-- All other sixth powers contribute multiples of the full sixth power of p. -/
theorem unit_lift {n p x : ℕ} {s : Finset ℕ} (sum : ∑ t ∈ s, t^6 = n^6)
    (one : (s.filter fun t => ¬p∣t).card = 1) (mem : x ∈ s) (unit : ¬p∣x) :
    x^6 ≡ n^6 [MOD p^6] := by
  have hx : x ∈ s.filter (fun t => ¬p∣t) := Finset.mem_filter.mpr ⟨mem, unit⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp one
  have ex : x = v := Finset.mem_singleton.mp (hv ▸ hx)
  have div : p^6 ∣ ∑ t ∈ s.erase x, t^6 := by
    apply Finset.dvd_sum
    intro t ht
    apply pow_dvd_pow_of_dvd
    by_contra h
    have hit : t ∈ s.filter (fun a => ¬p∣a) := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ht).2, h⟩
    have et : t = v := Finset.mem_singleton.mp (hv ▸ hit)
    exact (Finset.mem_erase.mp ht).1 (et.trans ex.symm)
  have z := Nat.modEq_zero_iff_dvd.mpr div
  have h := (z.add_right (x ^ 6)).symm
  rwa [Nat.zero_add, Finset.sum_erase_add _ _ mem, sum] at h


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- No base coprime to 42 below 1837 can carry a six-term representation. -/
theorem finite_cutoff {s : Finset ℕ} {n : ℕ}
    (sum : ∑ t ∈ s, t^6 = n^6) (lt : ∀ t∈s, t<n)
    (hn2 : ¬2∣n) (hn3 : ¬3∣n) (hn7 : ¬7∣n)
    (units : ∀ p : ℕ, p=2 ∨ p=3 ∨ p=7 → (s.filter fun t => ¬p∣t).card=1) :
    1837 ≤ n := by
  let sixthKey (x : ℕ) := x^6 % 117649
  let buckets : Std.TreeMap ℕ (List ℕ) :=
    (List.range 1837).foldl (fun acc x => acc.insert (sixthKey x) (x :: acc.getD (sixthKey x) [])) {}


  let eligible (n x : ℕ) : Bool :=
    (x % 2 == 0 || x^6 % 64 == n^6 % 64) &&
    (x % 3 == 0 || x^6 % 729 == n^6 % 729) &&
    (x % 7 == 0 || x^6 % 117649 == n^6 % 117649)

  let hasUnit (n p : ℕ) (xs : List ℕ) : Bool :=
    xs.any fun x => x<n && x % p != 0 && eligible n x

  let blocked (n : ℕ) : Bool :=
    n % 2 == 0 || n % 3 == 0 || n % 7 == 0 ||
    !hasUnit n 7 (buckets.getD (sixthKey n) []) || !hasUnit n 3 (List.range n) || !hasUnit n 2 (List.range n)
  have valid_eligible {x : ℕ} (mem : x ∈ s) : eligible n x := by
    have lift (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
        x%p=0 ∨ x^6 % (p^6) = n^6 % (p^6) := by
      by_cases h : p ∣ x
      · exact Or.inl (Nat.mod_eq_zero_of_dvd h)
      · exact Or.inr (unit_lift sum (units p hp) mem h)
    simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨lift 2 (by decide), lift 3 (by decide)⟩, lift 7 (by decide)⟩
  have indexed : (List.range 1837).all
      (fun x => (buckets.getD (sixthKey x) []).contains x) := by
    dsimp only [buckets, sixthKey]
    decide +kernel

  have table : (List.range 1837).all blocked := by
    dsimp only [blocked, hasUnit, eligible, buckets, sixthKey]
    decide +kernel
  by_contra! small
  have b := List.all_eq_true.mp table n (List.mem_range.mpr small)
  have witnesses (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
      hasUnit n p (if p=7 then buckets.getD (sixthKey n) [] else List.range n) := by
    have many := units p hp
    have pos : 0 < (s.filter fun t => ¬p∣t).card := by omega
    obtain ⟨t, inFilter⟩ := Finset.card_pos.mp pos
    obtain ⟨mem, nu⟩ := Finset.mem_filter.mp inFilter
    have tl := lt t mem
    apply List.any_eq_true.mpr
    refine ⟨t, ?_, ?_⟩
    · split
      next e =>
        subst p
        have div := unit_lift sum many mem nu
        have same : sixthKey t = sixthKey n := div
        rw [←same]
        exact List.contains_iff_mem.mp (List.all_eq_true.mp indexed t (List.mem_range.mpr (tl.trans small)))
      next => exact List.mem_range.mpr tl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨tl, fun e => nu (Nat.dvd_of_mod_eq_zero e)⟩, valid_eligible mem⟩
  have w2 := witnesses 2 (by decide)
  have w3 := witnesses 3 (by decide)
  have w7 := witnesses 7 (by decide)
  change hasUnit n 2 (List.range n) = true at w2
  change hasUnit n 3 (List.range n) = true at w3
  change hasUnit n 7 (buckets.getD (sixthKey n) []) = true at w7
  have h2 : n % 2 ≠ 0 := fun e => hn2 (Nat.dvd_of_mod_eq_zero e)
  have h3 : n % 3 ≠ 0 := fun e => hn3 (Nat.dvd_of_mod_eq_zero e)
  have h7 : n % 7 ≠ 0 := fun e => hn7 (Nat.dvd_of_mod_eq_zero e)
  simp [blocked, h2, h3, h7, w2, w3, w7] at b

/-- A represented 42-coprime base must meet the simultaneous local tests. -/
theorem lower_bound_of_rep {N : ℕ} (hcop : N.Coprime 42) (h : 0 < reps N) :
    1837 ≤ N := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp h
  obtain ⟨hsub, hc, he⟩ := mem_ways.mp hs
  have c := hcop
  rw [show 42 = 2*3*7 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at c
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp c.1.1.symm
  have h3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp c.1.2.symm
  have h7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp c.2.symm
  apply finite_cutoff he (strict_base hsub hc he) h2 h3 h7
  intro p hp
  have hnd : ¬ p ∣ N := by rcases hp with rfl|rfl|rfl <;> assumption
  simpa [hnd] using sixth_unit_count hc he hp

/-- All powers of 2, 3 and 7 times a positive coprime core below the cutoff
have zero representations. -/
theorem small_core_zero (a b c u : ℕ) (hcop : u.Coprime 42) (hu : u < 1837) :
    reps (2^a*3^b*7^c*u) = 0 := by
  have H (p k m : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) : reps (p^k*m) = reps m := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Nat.mul_assoc, reps_scale p _ hp, ih]
  rw [Nat.mul_assoc, Nat.mul_assoc, H 2 _ _ (by decide), H 3 _ _ (by decide),
    H 7 _ _ (by decide)]
  by_contra! h
  have := lower_bound_of_rep hcop (by omega : 0 < reps u)
  omega

/-- At a first represented base under divisibility, only primitive solutions count. -/
def H1 : Prop := ∀ N : ℕ, 1837 ≤ N → N.Coprime 42 →
  (∀ d : ℕ, d ∣ N → d < N → reps d = 0) →
  let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
  (W.filter (fun s => N.gcd (s.gcd id) = 1)).card ≠ 6

/-- With inherited representations, the primitive counts over divisors must
avoid six at a least counterexample whose primitive bases have LCM equal to N. -/
def H2 : Prop := ∀ N : ℕ, 1837 ≤ N → N.Coprime 42 →
  (∀ d : ℕ, d ∣ N → d < N → reps d ≤ 5) →
  (∃ d : ℕ, d ∣ N ∧ d < N ∧ 0 < reps d) →
  let W (d : ℕ) := ((Finset.Icc 1 d).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = d^6)
  (W N).lcm (fun s => N / N.gcd (s.gcd id)) = N →
  (∑ d ∈ N.divisors, ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card) ≠ 6

theorem main : H1 → H2 → OMA.R_oeis_a350430_R1.H2 := by
  intro h1 h2 N _ he
  obtain ⟨n, hpos, hn, eq, hsmall⟩ := least_counterexample ⟨N, he⟩
  have hi := lower_bound_of_rep hn (by omega : 0 < reps n)
  let W (d : ℕ) := ((Finset.Icc 1 d).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = d^6)
  let prim (d : ℕ) := ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card
  have total : (∑ d ∈ n.divisors, prim d) = 6 :=
    (reps_primitive_divisor_sum n hpos).symm.trans eq
  by_cases hd : ∃ d : ℕ, d ∣ n ∧ d < n ∧ 0 < reps d
  · let L := (W n).lcm (fun s => n / n.gcd (s.gcd id))
    have ⟨hdiv, hcount⟩ : L ∣ n ∧ reps L = reps n := by
      simpa only [primitive_base n hpos] using denominator_lcm n hpos
    have hL : L = n := by
      have hle := Nat.le_of_dvd hpos hdiv
      by_contra! hh
      have := hsmall L hdiv (by omega)
      omega
    exact h2 n hi hn hsmall hd hL total
  · have zero (d : ℕ) (hv : d ∣ n) (hlt : d < n) : reps d = 0 := by
      by_contra! h
      exact hd ⟨d, hv, hlt, by omega⟩
    have only : (∑ d ∈ n.divisors, prim d) = prim n := by
      apply Finset.sum_eq_single n
      · intro d hd' hdn
        obtain ⟨hv,_⟩ := Nat.mem_divisors.mp hd'
        have hz := zero d hv (_root_.lt_of_le_of_ne (Nat.le_of_dvd hpos hv) hdn)
        have hle : prim d ≤ reps d := Finset.card_filter_le _ _
        omega
      · intro h
        exact (h (Nat.mem_divisors.mpr ⟨dvd_rfl, hpos.ne'⟩)).elim
    exact h1 n hi hn zero (only.symm.trans total)

end OMA.R_oeis_a350430_R1_H2_R1
