import OMAStatements.S_mo_224155
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic

open OMA.S_mo_224155
open Subgroup

namespace OMA.P_mo_224155

lemma solvable_normal (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] :
    HasNontrivialNormalAbelianSubgroup G := by
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable G).solvable
  induction n with
  | zero => exact (top_ne_bot (α := Subgroup G) hn).elim
  | succ n ih =>
    by_cases h : derivedSeries G n = ⊥
    · exact ih h
    · refine ⟨derivedSeries G n, inferInstance, h, ?_⟩
      rw [derivedSeries_succ, commutator_eq_bot_iff_le_centralizer] at hn
      intro x hx y hy
      exact (mem_centralizer_iff.mp (hn hx) y hy).symm

lemma centerless_primes (G : Type*) [Group G] [Fintype G] (hc : 1 < Fintype.card G)
    (hz : IsCenterless G) : 2 ≤ (primeDivisors G).card := by
  classical
  by_contra! h
  have hc' : 1 < Nat.card G := by simpa [Nat.card_eq_fintype_card] using hc
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hc'
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hc'
  have he : (Nat.card G).primeFactors = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hp, fun q hq => ?_⟩
    have hh : (Nat.card G).primeFactors.card ≤ 1 := by simpa [primeDivisors, Nat.card_eq_fintype_card] using (show (primeDivisors G).card ≤ 1 by omega)
    exact Finset.card_le_one.mp hh q hq p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpp⟩
  have hP : IsPGroup p G := (isPGroup_iff_primeFactors_card_subset hpp.ne_zero).mpr (by rw [he, hpp.primeFactors])
  have : Group.IsNilpotent G := hP.isNilpotent
  exact Group.IsNilpotent.center_ne_bot (G := G) hz

lemma psolv {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : IsPGroup p G) : Group.IsSolvable G := by
  let : Group.IsNilpotent G := h.isNilpotent
  infer_instance

lemma normal_sylow_abelian {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hp : r.Prime) (hd : r ∣ Nat.card G) (h : HasNormalSylow r G) :
    HasNontrivialNormalAbelianSubgroup G := by
  let : Fact r.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h
  let := hP
  have : Nontrivial P := (P : Subgroup G).nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hd)
  have : Nontrivial (center P) := P.isPGroup'.center_nontrivial
  refine ⟨(center P).map (P : Subgroup G).subtype, inferInstance, ?_, ?_⟩
  · intro hb
    exact (center P).nontrivial_iff_ne_bot.mp inferInstance ((map_eq_bot_iff_of_injective (center P) (P : Subgroup G).subtype_injective).mp hb)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg (P : Subgroup G).subtype (mem_center_iff.mp ha b).symm

lemma index_prime_excluded {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : p ∉ (Nat.card (G ⧸ (P : Subgroup G))).primeFactors := by
  intro h
  exact P.not_dvd_index (Nat.dvd_of_mem_primeFactors h)

lemma prime_index_subset {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) :
    (Nat.card (G ⧸ (P : Subgroup G))).primeFactors ⊆ (Nat.card G).primeFactors.erase p := by
  intro x hx
  apply Finset.mem_erase.mpr
  refine ⟨?_, ?_⟩
  · intro he
    subst x
    exact index_prime_excluded P hx
  · exact Nat.primeFactors_mono (P : Subgroup G).index_dvd_card Nat.card_pos.ne' hx

lemma solvable_two {G : Type*} [Group G] [Finite G] (p q : ℕ)
    [Fact p.Prime] [Fact q.Prime] (Q : Sylow q G) [(Q : Subgroup G).Normal]
    (h : (Nat.card G).primeFactors ⊆ {p,q}) : Group.IsSolvable G := by
  have h' : (Nat.card (G ⧸ (Q : Subgroup G))).primeFactors ⊆ p.primeFactors := by
    intro x hx
    have hq := Finset.mem_erase.mp (prime_index_subset Q hx)
    have hxp := h hq.2
    rw [(Fact.out : p.Prime).primeFactors, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
    exact hxp.resolve_right hq.1
  have hP : IsPGroup p (G ⧸ (Q : Subgroup G)) :=
    (isPGroup_iff_primeFactors_card_subset (Fact.out : p.Prime).ne_zero).mpr h'
  exact (Group.isSolvable_iff_subgroup_quotient (Q : Subgroup G)).mpr
    ⟨psolv Q.isPGroup', psolv hP⟩

lemma tower {G : Type*} [Group G] [Fintype G] (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h : primeDivisors G = {p,q,r})
    (R : Sylow r G) [(R : Subgroup G).Normal] (hQ : HasNormalSylow q (G ⧸ (R : Subgroup G))) :
    Group.IsSolvable G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  have hG : (Nat.card G).primeFactors = {p,q,r} := by
    rw [Nat.card_eq_fintype_card]
    exact h
  have hR : (Nat.card (G ⧸ (R : Subgroup G))).primeFactors ⊆ {p,q} := by
    intro x hx
    have he := Finset.mem_erase.mp (prime_index_subset R hx)
    have hm := he.2
    rw [hG] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    exact hm.imp_right (fun h => h.resolve_right he.1)
  obtain ⟨Q, hQ⟩ := hQ
  let := hQ
  exact (Group.isSolvable_iff_subgroup_quotient (R : Subgroup G)).mpr
    ⟨psolv R.isPGroup', solvable_two p q Q hR⟩

lemma sylow_card {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (h : Nat.card G = p * n) (hn : ¬ p ∣ n) (P : Sylow p G) :
    Nat.card P = p := by
  rw [P.card_eq_multiplicity, h, Nat.factorization_mul (Fact.out : p.Prime).ne_zero (by
    intro e; exact hn (e ▸ dvd_zero p)), Finsupp.add_apply, (Fact.out : p.Prime).factorization,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hn, add_zero, pow_one]

lemma min_complement {G : Type*} [Group G] [Finite G] [IsZGroup G] {p n : ℕ}
    [Fact p.Prime] (h : Nat.card G = p * n) (hn : ¬ p ∣ n)
    (hm : (Nat.card G).minFac = p) : ∃ H : Subgroup G, H.Normal ∧ Nat.card H = n := by
  let P : Sylow p G := default
  have hc : IsCyclic P := inferInstance
  let K := (MonoidHom.transferSylow P (hc.normalizer_le_centralizer hm)).ker
  have hk := (hc.isComplement' hm).card_mul_card
  change Nat.card K * Nat.card P = Nat.card G at hk
  rw [sylow_card h hn P, h, mul_comm p n] at hk
  exact ⟨K, inferInstance, Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hk⟩

lemma squarefree_three {G : Type*} [Group G] [Fintype G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (h : Fintype.card G = p * q * r) :
    HasNormalSylow r G ∧ HasNontrivialNormalAbelianSubgroup G ∧ Group.IsSolvable G := by
  have hn : Nat.card G = p * (q * r) := by rw [Nat.card_eq_fintype_card, h, Nat.mul_assoc]
  have npq : ¬ p ∣ q := fun d => hp.ne_one ((Nat.dvd_prime hq).mp d |>.resolve_right hpq.ne)
  have npr : ¬ p ∣ r := fun d => hp.ne_one ((Nat.dvd_prime hr).mp d |>.resolve_right (hpq.trans hqr).ne)
  have nqr : ¬ q ∣ r := fun d => hq.ne_one ((Nat.dvd_prime hr).mp d |>.resolve_right hqr.ne)
  have hcop : p.Coprime (q*r) := hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul npq npr)
  have hs : Squarefree (Nat.card G) := by
    rw [hn, Nat.squarefree_mul hcop, Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr nqr)]
    exact ⟨hp.squarefree, hq.squarefree, hr.squarefree⟩
  let : IsZGroup G := IsZGroup.of_squarefree hs
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  have hmin : (Nat.card G).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (by rw [hn]; exact dvd_mul_right p (q*r)))
    have hd : (Nat.card G).minFac ∣ p * (q * r) := by
      conv_rhs => rw [← hn]
      exact Nat.minFac_dvd _
    have hm := Nat.minFac_prime (show Nat.card G ≠ 1 by rw [hn]; exact (one_lt_mul_of_lt_of_le hp.one_lt (one_lt_mul_of_lt_of_le hq.one_lt hr.one_lt.le).le).ne' )
    rcases hm.dvd_mul.mp hd with hd | hd
    · have := ((Nat.dvd_prime hp).mp hd).resolve_left hm.ne_one
      omega
    · rcases hm.dvd_mul.mp hd with hd | hd
      · have := ((Nat.dvd_prime hq).mp hd).resolve_left hm.ne_one
        omega
      · have := ((Nat.dvd_prime hr).mp hd).resolve_left hm.ne_one
        omega
  obtain ⟨H, hH, hcard⟩ := min_complement hn (hp.not_dvd_mul npq npr) hmin
  let := hH
  have hminH : (Nat.card H).minFac = q := by
    apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (by rw [hcard]; exact dvd_mul_right q r))
    have hd : (Nat.card H).minFac ∣ q * r := by
      conv_rhs => rw [← hcard]
      exact Nat.minFac_dvd _
    have hm := Nat.minFac_prime (show Nat.card H ≠ 1 by rw [hcard]; exact (one_lt_mul_of_lt_of_le hq.one_lt hr.one_lt.le).ne')
    rcases hm.dvd_mul.mp hd with hd | hd
    · have := ((Nat.dvd_prime hq).mp hd).resolve_left hm.ne_one
      omega
    · have := ((Nat.dvd_prime hr).mp hd).resolve_left hm.ne_one
      omega
  obtain ⟨K, hK, hkcard⟩ := min_complement hcard nqr hminH
  let := hK
  have hKp : IsPGroup r K := IsPGroup.of_card (n := 1) (by simpa using hkcard)
  have hkIdx : ¬ r ∣ K.index := by
    have hc := K.card_mul_index
    rw [hkcard,hcard, mul_comm q r] at hc
    have e := Nat.eq_of_mul_eq_mul_left hr.pos hc
    rw [e]
    exact fun hd => (not_le_of_gt hqr) (Nat.le_of_dvd hq.pos hd)
  let T : Sylow r H := hKp.toSylow hkIdx
  let : K.Characteristic := Sylow.characteristic_of_normal T hK
  let L := K.map H.subtype
  have hL : Nat.card L = r := (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).symm.toEquiv).trans hkcard
  have hLp : IsPGroup r L := IsPGroup.of_card (n := 1) (by simpa using hL)
  have hLidx : ¬ r ∣ L.index := by
    have hc := L.card_mul_index
    rw [hL, hn, show p * (q * r) = r * (q * p) by ac_rfl] at hc
    have e := Nat.eq_of_mul_eq_mul_left hr.pos hc
    rw [e]
    exact hr.not_dvd_mul (fun d => (not_le_of_gt hqr) (Nat.le_of_dvd hq.pos d))
      (fun d => (not_le_of_gt (hpq.trans hqr)) (Nat.le_of_dvd hp.pos d))
  have hnorm : HasNormalSylow r G := ⟨hLp.toSylow hLidx, by change L.Normal; dsimp [L]; infer_instance⟩
  exact ⟨hnorm, normal_sylow_abelian hr (by rw [hn]; exact dvd_mul_of_dvd_right (dvd_mul_left r q) p) hnorm, inferInstance⟩

lemma pi_solvable {A : Type*} [Group A] [Group.IsSolvable A] (k : ℕ) :
    Group.IsSolvable (Fin k → A) := by
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable A).solvable
  refine ⟨n, eq_bot_iff.mpr ?_⟩
  intro x hx
  apply mem_bot.mpr
  funext i
  have h := map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : Fin k => A) i) n (mem_map_of_mem _ hx)
  simpa [hn] using h

lemma pi_center {A : Type*} [Group A] (h : center A = ⊥) (k : ℕ) :
    center (Fin k → A) = ⊥ := by
  rw [Subgroup.center_pi]
  simp only [h, Subgroup.pi_bot]

lemma no_abelian_image {G A : Type*} [Group G] [Group A] [IsSimpleGroup A]
    (ha : ¬ IsMulCommutative A) (f : G →* A) (hf : Function.Surjective f)
    (N : Subgroup G) (hN : N.Normal) (hc : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) :
    N.map f = ⊥ := by
  rcases (hN.map f hf).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    apply ha
    rw [isMulCommutative_iff]
    intro a b
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (show a ∈ N.map f by rw [h]; trivial)
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (show b ∈ N.map f by rw [h]; trivial)
    simpa using congrArg f (hc x hx y hy)

lemma examples (k : ℕ) (hk : 1 ≤ k) :
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 30 ^ k ∧ primeDivisors G = {2,3,5} ∧
          IsCenterless G ∧ Group.IsSolvable G ∧ HasNontrivialNormalAbelianSubgroup G) ∧
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 60 ^ k ∧ primeDivisors G = {2,3,5} ∧
          IsCenterless G ∧ ¬ Group.IsSolvable G ∧ ¬ HasNontrivialNormalAbelianSubgroup G) ∧
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 30 * 60 ^ k ∧ primeDivisors G = {2,3,5} ∧
          IsCenterless G ∧ ¬ Group.IsSolvable G ∧ HasNontrivialNormalAbelianSubgroup G) := by
  classical
  let D := DihedralGroup 15
  let A := alternatingGroup (Fin 5)
  have hD : Fintype.card D = 30 := by simp [D, DihedralGroup.card]
  have hA : Fintype.card A = 60 := by
    change Fintype.card (alternatingGroup (Fin 5)) = 60
    rw [card_alternatingGroup]
    decide
  have hcD : center D = ⊥ := DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)
  have hcA : center A = ⊥ := alternatingGroup.center_eq_bot (by simp)
  have hnc : ¬ IsMulCommutative A := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three]
    simp
  have hns : ¬ Group.IsSolvable A := fun h => hnc (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
  have : Group.IsSolvable D := by
    have : IsZGroup D := IsZGroup.of_squarefree (by
      rw [Nat.card_eq_fintype_card, hD]
      change Squarefree (2 * (3 * 5))
      rw [Nat.squarefree_mul (show Nat.Coprime 2 (3 * 5) by decide), Nat.squarefree_mul (show Nat.Coprime 3 5 by decide)]
      exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩)
    infer_instance
  have : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_eq_fintype_card,hD]; decide)
  let i : Fin k := ⟨0, by omega⟩
  have hdc : Fintype.card (Fin k → D) = 30 ^ k := by simp [hD]
  have hac : Fintype.card (Fin k → A) = 60 ^ k := by simp [hA]
  have : Nontrivial (Fin k → D) := Function.Injective.nontrivial (f := fun a : D => fun _ : Fin k => a) (fun a b h => congrFun h i)
  have : Group.IsSolvable (Fin k → D) := pi_solvable k
  have han : ¬ Group.IsSolvable (Fin k → A) := fun h => hns (Group.isSolvable_of_surjective (f := Pi.evalMonoidHom (fun _ : Fin k => A) i) (fun a => ⟨fun _ => a, rfl⟩))
  have hab : ¬ HasNontrivialNormalAbelianSubgroup (Fin k → A) := by
    rintro ⟨N,hN,hn,hc⟩
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    funext j
    have h := no_abelian_image hnc (Pi.evalMonoidHom (fun _ : Fin k => A) j) (fun a => ⟨fun _ => a, rfl⟩) N hN hc
    exact mem_bot.mp (h ▸ mem_map_of_mem _ hx)
  refine ⟨⟨Fin k → D, inferInstance, inferInstance, hdc, ?_, pi_center hcD k, inferInstance, solvable_normal _⟩,
    ⟨Fin k → A, inferInstance, inferInstance, hac, ?_, pi_center hcA k, han, hab⟩,
    ⟨D × (Fin k → A), inferInstance, inferInstance, by simp [hD,hac], ?_, ?_, ?_, ?_⟩⟩
  · rw [primeDivisors, hdc, Nat.primeFactors_pow _ (by omega)]; decide_cbv
  · rw [primeDivisors, hac, Nat.primeFactors_pow _ (by omega)]; decide_cbv
  · rw [primeDivisors, Fintype.card_prod, hD, hac, Nat.primeFactors_mul (by decide) (pow_ne_zero _ (by decide)), Nat.primeFactors_pow _ (by omega)]; decide_cbv
  · unfold IsCenterless
    rw [Subgroup.center_prod, hcD, pi_center hcA]
    simp
  · intro h
    exact han (Group.isSolvable_of_surjective (f := MonoidHom.snd D (Fin k → A)) (fun a => ⟨(1,a),rfl⟩))
  · obtain ⟨N,hN,hn,hc⟩ := solvable_normal D
    let := hN
    refine ⟨N.prod (⊥ : Subgroup (Fin k → A)), inferInstance, ?_, ?_⟩
    · intro h
      apply hn
      apply eq_bot_iff.mpr
      intro x hx
      have h' : (x, 1) ∈ N.prod (⊥ : Subgroup (Fin k → A)) := ⟨hx, one_mem _⟩
      exact mem_bot.mpr (congrArg Prod.fst (mem_bot.mp (h ▸ h')))
    · intro x hx y hy
      exact Prod.ext (hc x.1 hx.1 y.1 hy.1) (by simp [mem_bot.mp hx.2, mem_bot.mp hy.2])

end OMA.P_mo_224155

open OMA.P_mo_224155

theorem OMA.solution : type_of% @OMA.S_mo_224155.main := by
  refine ⟨⟨?_, centerless_primes⟩, ⟨?_, ?_, ?_⟩, examples⟩
  · intro G _ _ h hs
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by simpa [Nat.card_eq_fintype_card] using h)
    exact solvable_normal G
  · intro G _ _ r h hs
    exact normal_sylow_abelian (Nat.prime_of_mem_primeFactors h) (by simpa [Nat.card_eq_fintype_card] using Nat.dvd_of_mem_primeFactors h) hs
  · intro G _ _ p q r hp hq hr _ _ _ h R _ hQ
    have hrmem : r ∈ primeDivisors G := by simp [h]
    exact ⟨tower p q r hp hq hr h R hQ, normal_sylow_abelian hr (by simpa [Nat.card_eq_fintype_card] using Nat.dvd_of_mem_primeFactors hrmem) ⟨R, inferInstance⟩⟩
  · intro G _ _ p q r hp hq hr hpq hqr h
    exact squarefree_three hp hq hr hpq hqr h
