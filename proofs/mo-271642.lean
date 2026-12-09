import OMAStatements.S_mo_271642

namespace OMA.S_mo_271642_proof

open Ideal IsLocalRing RingTheory.Sequence
open scoped Pointwise


/-- If `x ∈ maximalIdeal S` avoids all minimal primes of `S` and `ringKrullDim S ≤ k + 1`,
then `ringKrullDim (S ⧸ span {x}) ≤ k`. -/
lemma ringKrullDim_quot_span_singleton_le_of_notMem_minimalPrimes {S : Type*} [CommRing S]
    [IsLocalRing S] {k : ℕ} (hdim : ringKrullDim S ≤ ((k + 1 : ℕ) : WithBot ℕ∞))
    {x : S} (hx_max : x ∈ maximalIdeal S) (hx_min : ∀ Q ∈ minimalPrimes S, x ∉ Q) :
    ringKrullDim (S ⧸ Ideal.span {x}) ≤ (k : WithBot ℕ∞) := by
  have hnt : Nontrivial (S ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_max))
  have : Nonempty (PrimeSpectrum (S ⧸ Ideal.span {x})) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
  have : Nonempty (PrimeSpectrum S) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  have hcast : (k : WithBot ℕ∞) = ((k : ℕ∞) : WithBot ℕ∞) := rfl
  rw [hcast]
  apply WithBot.coe_le_coe.mpr
  refine iSup_le fun p => ?_
  let q₀ : LTSeries (PrimeSpectrum S) :=
    p.map (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {x}))) (fun a b hab => by
      refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
      intro heq
      apply hab.ne
      apply PrimeSpectrum.ext
      exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        (congrArg PrimeSpectrum.asIdeal heq))
  obtain ⟨R₀, hR₀_min, hR₀_le⟩ :=
    Ideal.exists_minimalPrimes_le (J := (q₀.head).asIdeal) bot_le
  have hR₀_lt : (⟨R₀, hR₀_min.1.1⟩ : PrimeSpectrum S) < q₀.head := by
    refine lt_of_le_of_ne hR₀_le ?_
    intro heq
    have hx_in_head : x ∈ (q₀.head).asIdeal := by
      change Ideal.Quotient.mk (Ideal.span {x}) x ∈ (p.head).asIdeal
      have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
      rw [h0]
      exact (p.head).asIdeal.zero_mem
    have hR₀_eq : R₀ = (q₀.head).asIdeal := congrArg PrimeSpectrum.asIdeal heq
    exact hx_min R₀ hR₀_min (hR₀_eq.symm ▸ hx_in_head)
  let q := q₀.cons ⟨R₀, hR₀_min.1.1⟩ hR₀_lt
  have hq_le : (q.length : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
    refine le_trans ?_ hdim
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    have hq_cast : (q.length : WithBot ℕ∞) = ((q.length : ℕ∞) : WithBot ℕ∞) := rfl
    rw [hq_cast]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun r : LTSeries (PrimeSpectrum S) => (r.length : ℕ∞)) q)
  have hq_eq : q.length = p.length + 1 := by simp [q, q₀]; rfl
  rw [hq_eq] at hq_le
  have hnat : p.length + 1 ≤ k + 1 := by exact_mod_cast hq_le
  exact_mod_cast (show p.length ≤ k by omega)

/-- Any Noetherian local ring of Krull dimension `≤ n` has a system of parameters of size `≤ n`:
a finset `s ⊆ maximalIdeal T` with `s.card ≤ n` and `maximalIdeal T ∈ (span s).minimalPrimes`. -/
lemma exists_finset_mem_minimalPrimes_maximalIdeal :
    ∀ (n : ℕ) {T : Type*} [CommRing T] [IsNoetherianRing T] [IsLocalRing T],
      ringKrullDim T ≤ (n : WithBot ℕ∞) →
      ∃ s : Finset T, s.card ≤ n ∧ (∀ a ∈ s, a ∈ maximalIdeal T) ∧
        maximalIdeal T ∈ (Ideal.span (s : Set T)).minimalPrimes := by
  intro n
  induction n with
  | zero =>
    intro T _ _ _ hdim
    refine ⟨∅, Nat.le_refl 0, by simp, ?_⟩
    rw [Finset.coe_empty, Ideal.span_empty]
    refine ⟨⟨maximalIdeal.isMaximal T |>.isPrime, bot_le⟩, fun Q hQ _ => ?_⟩
    by_contra hnot
    have hlt : Q < maximalIdeal T :=
      lt_of_le_of_ne (le_maximalIdeal hQ.1.ne_top) (fun heq => hnot heq.ge)
    have : Q.IsPrime := hQ.1
    have h1 : (1 : ℕ∞) ≤ (maximalIdeal T).height := by
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      calc (1 : ℕ∞) = 0 + 1 := (zero_add 1).symm
        _ ≤ Q.height + 1 := by gcongr; exact zero_le
        _ ≤ (maximalIdeal T).height := this
    have hdim_ge : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim T := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact WithBot.coe_le_coe.mpr h1
    have hbad : (1 : ℕ) ≤ 0 := by exact_mod_cast hdim_ge.trans hdim
    omega
  | succ n ih =>
    intro T _ _ _ hdim
    classical
    by_cases hle : ringKrullDim T ≤ (n : WithBot ℕ∞)
    · obtain ⟨s, hcard, hmem, hmin⟩ := ih hle
      exact ⟨s, hcard.trans (Nat.le_succ n), hmem, hmin⟩
    · -- Pick x ∈ maximalIdeal T outside all minimal primes of T
      have hfin : (minimalPrimes T).Finite := minimalPrimes.finite_of_isNoetherianRing T
      let mp : Finset (Ideal T) := hfin.toFinset
      have hnot_sub : ¬ ((maximalIdeal T : Set T) ⊆ ⋃ Q ∈ mp, (Q : Set T)) := by
        intro hsub
        obtain ⟨Q, hQmp, hleQ⟩ := (Ideal.subset_union_prime (s := mp) (f := id) 0 0
          (fun Q hQ _ _ => (hfin.mem_toFinset.mp hQ).1.1)).mp hsub
        have hQmin := hfin.mem_toFinset.mp hQmp
        have hQeq : Q = maximalIdeal T := le_antisymm (le_maximalIdeal hQmin.1.1.ne_top) hleQ
        have h0 : (maximalIdeal T).height = 0 := by
          change (⟨maximalIdeal T, (maximalIdeal.isMaximal T).isPrime⟩ :
            PrimeSpectrum T).asIdeal.height = 0
          rw [PrimeSpectrum.height_eq_orderHeight, Order.height_eq_zero]
          intro q hq
          exact hQeq ▸ (hQmin.2 ⟨q.isPrime, bot_le⟩ (hQeq.symm ▸ hq))
        have hdim0 : ringKrullDim T = 0 := by
          rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h0]; rfl
        have hle0 : ringKrullDim T ≤ (n : WithBot ℕ∞) := by
          rw [hdim0]; exact_mod_cast Nat.zero_le n
        exact hle hle0
      obtain ⟨x, hx_max, hx_not⟩ := Set.not_subset.mp hnot_sub
      have hx_min : ∀ Q ∈ minimalPrimes T, x ∉ Q := fun Q hQ hxQ =>
        hx_not (Set.mem_iUnion₂.mpr ⟨Q, hfin.mem_toFinset.mpr hQ, hxQ⟩)
      have hnt : Nontrivial (T ⧸ Ideal.span {x}) :=
        Ideal.Quotient.nontrivial_iff.mpr (by
          rw [ne_eq, Ideal.span_singleton_eq_top]
          exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_max))
      have : IsLocalRing (T ⧸ Ideal.span {x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective
      have hdim_q : ringKrullDim (T ⧸ Ideal.span {x}) ≤ (n : WithBot ℕ∞) :=
        ringKrullDim_quot_span_singleton_le_of_notMem_minimalPrimes hdim hx_max hx_min
      obtain ⟨s', hs'_card, hs'_mem, hs'_min⟩ := ih hdim_q
      have hlift_ex : ∀ y : T ⧸ Ideal.span {x}, ∃ z : T, Ideal.Quotient.mk (Ideal.span {x}) z = y :=
        Ideal.Quotient.mk_surjective
      choose lift hlift using hlift_ex
      let s : Finset T := insert x (s'.image lift)
      refine ⟨s, ?_, ?_, ?_⟩
      · calc s.card ≤ (s'.image lift).card + 1 := Finset.card_insert_le _ _
          _ ≤ s'.card + 1 := by gcongr; exact Finset.card_image_le
          _ ≤ n + 1 := by omega
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hx_max
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha'
          have hmy : y ∈ maximalIdeal (T ⧸ Ideal.span {x}) := hs'_mem y hy
          by_contra hnot
          have hu : IsUnit (lift y) :=
            notMem_maximalIdeal.mp hnot
          have huy : IsUnit y := by
            rw [← hlift y]
            exact hu.map (Ideal.Quotient.mk (Ideal.span {x}))
          exact (mem_nonunits_iff.mp ((mem_maximalIdeal y).mp hmy)) huy
      · have hs_le : Ideal.span (s : Set T) ≤ maximalIdeal T := by
          rw [Ideal.span_le]
          intro a ha
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
          · exact hx_max
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha'
            have hmy : y ∈ maximalIdeal (T ⧸ Ideal.span {x}) := hs'_mem y hy
            by_contra hnot
            have huy : IsUnit y := by
              rw [← hlift y]
              exact (notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk (Ideal.span {x}))
            exact (mem_nonunits_iff.mp ((mem_maximalIdeal y).mp hmy)) huy
        refine ⟨⟨(maximalIdeal.isMaximal T).isPrime, hs_le⟩, fun Q hQ hQm => ?_⟩
        have hxQ : x ∈ Q :=
          hQ.2 (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        have hspan_x : Ideal.span {x} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hxQ
        let Q' : Ideal (T ⧸ Ideal.span {x}) := Q.map (Ideal.Quotient.mk (Ideal.span {x}))
        have : Q.IsPrime := hQ.1
        have hQ'_prime : Q'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hspan_x)
        have hs'_le_Q' : Ideal.span (s' : Set (T ⧸ Ideal.span {x})) ≤ Q' := by
          rw [Ideal.span_le]
          intro y hy
          have hly : lift y ∈ Q :=
            hQ.2 (Ideal.subset_span (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hy))))
          rw [← hlift y]
          exact Ideal.mem_map_of_mem _ hly
        have hQ'_le_max : Q' ≤ maximalIdeal (T ⧸ Ideal.span {x}) :=
          le_maximalIdeal hQ'_prime.ne_top
        have hmax_le_Q' : maximalIdeal (T ⧸ Ideal.span {x}) ≤ Q' :=
          hs'_min.2 ⟨hQ'_prime, hs'_le_Q'⟩ hQ'_le_max
        intro a ha
        have ha' : Ideal.Quotient.mk (Ideal.span {x}) a ∈ Q' := by
          apply hmax_le_Q'
          rw [mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          obtain ⟨u, hu_eq⟩ := hu
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : T ⧸ Ideal.span {x})
          have h1 : Ideal.Quotient.mk (Ideal.span {x}) (a * b - 1) = 0 := by
            rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self]
          have hmem_x : a * b - 1 ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp h1
          have h1_mem : (1 : T) ∈ maximalIdeal T := by
            have hab : a * b ∈ maximalIdeal T := (maximalIdeal T).mul_mem_right b ha
            have hsub : a * b - (a * b - 1) ∈ maximalIdeal T :=
              (maximalIdeal T).sub_mem hab
                (((Ideal.span_singleton_le_iff_mem _).mpr hx_max) hmem_x)
            simp at hsub
          exact (maximalIdeal.isMaximal T).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
        have hcom := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective Q
        change Q'.comap (Ideal.Quotient.mk (Ideal.span {x})) = _ at hcom
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hspan_x] at hcom
        rw [← hcom]
        exact ha'

/-- Krull dimension drops by at most 1 when modding out a Noetherian local ring by one element
of its maximal ideal. -/
lemma ringKrullDim_le_ringKrullDim_quot_span_singleton_add_one {T : Type*} [CommRing T]
    [IsNoetherianRing T] [IsLocalRing T] {x : T} (hx : x ∈ maximalIdeal T) :
    ringKrullDim T ≤ ringKrullDim (T ⧸ Ideal.span {x}) + 1 := by
  have hnt : Nontrivial (T ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx))
  have : IsLocalRing (T ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  cases hq : ringKrullDim (T ⧸ Ideal.span {x}) with
  | bot =>
    have hnn := ringKrullDim_nonneg_of_nontrivial (R := T ⧸ Ideal.span {x})
    rw [hq] at hnn
    exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
  | coe v =>
    cases v with
    | top =>
      have : (⊤ : WithBot ℕ∞) + 1 = ⊤ := rfl
      exact le_top
    | coe r =>
      classical
      obtain ⟨s', hs'_card, hs'_mem, hs'_min⟩ :=
        exists_finset_mem_minimalPrimes_maximalIdeal r (T := T ⧸ Ideal.span {x}) (le_of_eq hq)
      choose lift hlift using Ideal.Quotient.mk_surjective (I := Ideal.span {x})
      let s : Finset T := insert x (s'.image lift)
      have hmin : maximalIdeal T ∈ (Ideal.span (s : Set T)).minimalPrimes := by
        have hs_le : Ideal.span (s : Set T) ≤ maximalIdeal T := by
          rw [Ideal.span_le]
          intro a ha
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
          · exact hx
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha'
            have hmy := hs'_mem y hy
            by_contra hnot
            have huy : IsUnit y := by
              rw [← hlift y]
              exact (notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk (Ideal.span {x}))
            exact (mem_nonunits_iff.mp ((mem_maximalIdeal y).mp hmy)) huy
        refine ⟨⟨(maximalIdeal.isMaximal T).isPrime, hs_le⟩, fun Q hQ _ => ?_⟩
        have hxQ : x ∈ Q :=
          hQ.2 (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        have hspan_x : Ideal.span {x} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hxQ
        let Q' : Ideal (T ⧸ Ideal.span {x}) := Q.map (Ideal.Quotient.mk (Ideal.span {x}))
        have : Q.IsPrime := hQ.1
        have hQ'_prime : Q'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hspan_x)
        have hs'_le_Q' : Ideal.span (s' : Set (T ⧸ Ideal.span {x})) ≤ Q' := by
          rw [Ideal.span_le]
          intro y hy
          have hly : lift y ∈ Q :=
            hQ.2 (Ideal.subset_span (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hy))))
          rw [← hlift y]
          exact Ideal.mem_map_of_mem _ hly
        have hmax_le_Q' : maximalIdeal (T ⧸ Ideal.span {x}) ≤ Q' :=
          hs'_min.2 ⟨hQ'_prime, hs'_le_Q'⟩ (le_maximalIdeal hQ'_prime.ne_top)
        intro a ha
        have ha' : Ideal.Quotient.mk (Ideal.span {x}) a ∈ Q' := by
          apply hmax_le_Q'
          rw [mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          obtain ⟨u, hu_eq⟩ := hu
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : T ⧸ Ideal.span {x})
          have h1 : Ideal.Quotient.mk (Ideal.span {x}) (a * b - 1) = 0 := by
            rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self]
          have hmem_x : a * b - 1 ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp h1
          have h1_mem : (1 : T) ∈ maximalIdeal T := by
            have hab : a * b ∈ maximalIdeal T := (maximalIdeal T).mul_mem_right b ha
            have hsub : a * b - (a * b - 1) ∈ maximalIdeal T :=
              (maximalIdeal T).sub_mem hab
                (((Ideal.span_singleton_le_iff_mem _).mpr hx) hmem_x)
            simp at hsub
          exact (maximalIdeal.isMaximal T).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
        have hcom := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective Q
        change Q'.comap (Ideal.Quotient.mk (Ideal.span {x})) = _ at hcom
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hspan_x] at hcom
        rw [← hcom]
        exact ha'
      have hht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
      have hcard : s.card ≤ r + 1 := by
        calc s.card ≤ (s'.image lift).card + 1 := Finset.card_insert_le _ _
          _ ≤ s'.card + 1 := by gcongr; exact Finset.card_image_le
          _ ≤ r + 1 := by omega
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      have hle_coe : ((maximalIdeal T).height : WithBot ℕ∞) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
        apply WithBot.coe_le_coe.mpr
        exact hht.trans (by exact_mod_cast hcard)
      simpa [Nat.cast_add] using hle_coe

/-- Modding out a Noetherian local ring by `l.length` elements of `maximalIdeal T` drops Krull
dimension by at most `l.length`. -/
lemma ringKrullDim_le_ringKrullDim_quot_ofList_add_length_aux :
    ∀ (n : ℕ) {T : Type*} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (l : List T),
      l.length = n →
      (∀ a ∈ l, a ∈ maximalIdeal T) →
      ringKrullDim T ≤ ringKrullDim (T ⧸ Ideal.ofList l) + l.length := by
  intro n
  induction n with
  | zero =>
    intro T _ _ _ l hlen _
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, add_zero]
      have hbot : Ideal.ofList ([] : List T) = ⊥ := Ideal.ofList_nil
      rw [hbot]
      exact le_of_eq (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot T).symm)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro T _ _ _ l hlen hmem
    cases l with
    | nil => simp at hlen
    | cons x l' =>
      have hx : x ∈ maximalIdeal T := hmem x List.mem_cons_self
      have hnt : Nontrivial (T ⧸ Ideal.span {x}) :=
        Ideal.Quotient.nontrivial_iff.mpr (by
          rw [ne_eq, Ideal.span_singleton_eq_top]
          exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx))
      have : IsLocalRing (T ⧸ Ideal.span {x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
      have hstep1 := ringKrullDim_le_ringKrullDim_quot_span_singleton_add_one hx
      let l'' := l'.map (Ideal.Quotient.mk (Ideal.span {x}))
      have hmem' : ∀ y ∈ l'', y ∈ maximalIdeal (T ⧸ Ideal.span {x}) := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        have ha_max := hmem a (List.mem_cons_of_mem _ ha)
        change Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (T ⧸ Ideal.span {x})
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨u, hu_eq⟩ := hu
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : T ⧸ Ideal.span {x})
        have h1 : Ideal.Quotient.mk (Ideal.span {x}) (a * b - 1) = 0 := by
          rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self]
        have hmem_x : a * b - 1 ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp h1
        have h1_mem : (1 : T) ∈ maximalIdeal T := by
          have hab : a * b ∈ maximalIdeal T := (maximalIdeal T).mul_mem_right b ha_max
          have hsub : a * b - (a * b - 1) ∈ maximalIdeal T :=
            (maximalIdeal T).sub_mem hab (((Ideal.span_singleton_le_iff_mem _).mpr hx) hmem_x)
          simp at hsub
        exact (maximalIdeal.isMaximal T).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
      have hl''_len : l''.length = n := by
        simp [l'']
        exact Nat.succ.inj hlen
      have hstep2 := ih l'' hl''_len hmem'
      have hle_span : Ideal.span {x} ≤ Ideal.ofList (x :: l') := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span List.mem_cons_self
      have hmap_eq : (Ideal.ofList (x :: l')).map (Ideal.Quotient.mk (Ideal.span {x})) =
          Ideal.ofList l'' := by
        rw [Ideal.map_ofList]
        simp only [List.map_cons, Ideal.ofList_cons, l'']
        have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
      have hquot_eq : ringKrullDim ((T ⧸ Ideal.span {x}) ⧸ Ideal.ofList l'') =
          ringKrullDim (T ⧸ Ideal.ofList (x :: l')) := by
        rw [← hmap_eq]
        exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle_span)
      rw [hquot_eq] at hstep2
      have hlen_cast : ((x :: l').length : WithBot ℕ∞) = (l''.length : WithBot ℕ∞) + 1 := by
        simp [l'', Nat.cast_add]
      rw [hlen_cast, ← add_assoc]
      calc ringKrullDim T ≤ ringKrullDim (T ⧸ Ideal.span {x}) + 1 := hstep1
        _ ≤ (ringKrullDim (T ⧸ Ideal.ofList (x :: l')) + l''.length) + 1 := by gcongr

lemma ringKrullDim_le_ringKrullDim_quot_ofList_add_length {T : Type*} [CommRing T]
    [IsNoetherianRing T] [IsLocalRing T] (l : List T) (hmem : ∀ a ∈ l, a ∈ maximalIdeal T) :
    ringKrullDim T ≤ ringKrullDim (T ⧸ Ideal.ofList l) + l.length :=
  ringKrullDim_le_ringKrullDim_quot_ofList_add_length_aux l.length l rfl hmem

/-- Prime-avoidance helper: if a finite infimum of ideals is contained in a prime ideal `Q₀`,
then one of the ideals is contained in `Q₀`. -/
lemma exists_le_of_finset_inf_le_prime {S : Type*} [CommRing S] (s : Finset (Ideal S))
    {Q₀ : Ideal S} (hQ₀ : Q₀.IsPrime) (h : s.inf id ≤ Q₀) : ∃ Q ∈ s, Q ≤ Q₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at h
    exact absurd (top_le_iff.mp h) hQ₀.ne_top
  | insert Q s hQs ih =>
    rw [Finset.inf_insert] at h
    rcases hQ₀.inf_le.mp h with hQ | hs
    · exact ⟨Q, Finset.mem_insert_self _ _, hQ⟩
    · obtain ⟨Q', hQ's, hQ'le⟩ := ih hs
      exact ⟨Q', Finset.mem_insert_of_mem hQ's, hQ'le⟩

/-- In a Noetherian local ring of positive Krull dimension, there exists `x ∈ maximalIdeal S`
with `x ∉ (maximalIdeal S)^2` avoiding all minimal primes of `S`. -/
lemma exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] {k : ℕ}
    (hdim : ringKrullDim S = ((k + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ x ∈ maximalIdeal S, x ∉ (maximalIdeal S) ^ 2 ∧ ∀ Q ∈ minimalPrimes S, x ∉ Q := by
  classical
  have hfin : (minimalPrimes S).Finite := minimalPrimes.finite_of_isNoetherianRing S
  let mp : Finset (Ideal S) := hfin.toFinset
  have hnot_sub : ¬ ((maximalIdeal S : Set S) ⊆ ⋃ Q ∈ mp, (Q : Set S)) := by
    intro hsub
    obtain ⟨Q, hQmp, hleQ⟩ := (Ideal.subset_union_prime (s := mp) (f := id) 0 0
      (fun Q hQ _ _ => (hfin.mem_toFinset.mp hQ).1.1)).mp hsub
    have hQmin := hfin.mem_toFinset.mp hQmp
    have hQeq : Q = maximalIdeal S := le_antisymm (le_maximalIdeal hQmin.1.1.ne_top) hleQ
    have h0 : (maximalIdeal S).height = 0 := by
      change (⟨maximalIdeal S, (maximalIdeal.isMaximal S).isPrime⟩ :
        PrimeSpectrum S).asIdeal.height = 0
      rw [PrimeSpectrum.height_eq_orderHeight, Order.height_eq_zero]
      intro q hq
      exact hQeq ▸ (hQmin.2 ⟨q.isPrime, bot_le⟩ (hQeq.symm ▸ hq))
    have hdim0 : ringKrullDim S = 0 := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h0]; rfl
    rw [hdim] at hdim0
    have : k + 1 = 0 := by exact_mod_cast hdim0
    omega
  obtain ⟨a, ha_max, ha_not⟩ := Set.not_subset.mp hnot_sub
  have ha_min : ∀ Q ∈ minimalPrimes S, a ∉ Q := fun Q hQ haQ =>
    ha_not (Set.mem_iUnion₂.mpr ⟨Q, hfin.mem_toFinset.mpr hQ, haQ⟩)
  by_cases ha_sq : a ∉ (maximalIdeal S) ^ 2
  · exact ⟨a, ha_max, ha_sq, ha_min⟩
  · push Not at ha_sq
    have hnot_field : ¬ IsField S := by
      intro hf
      have h0 := ringKrullDim_eq_zero_of_isField hf
      rw [hdim] at h0
      have : k + 1 = 0 := by exact_mod_cast h0
      omega
    have hm_ne_sq : maximalIdeal S ≠ (maximalIdeal S) ^ 2 := by
      intro heq
      have hsub : Subsingleton (CotangentSpace S) := by
        rw [CotangentSpace, (maximalIdeal S).cotangent_subsingleton_iff]
        show maximalIdeal S * maximalIdeal S = maximalIdeal S
        rw [← pow_two]
        exact heq.symm
      exact hnot_field (subsingleton_cotangentSpace_iff.mp hsub)
    have hm_not_le : ¬ (maximalIdeal S ≤ (maximalIdeal S) ^ 2) := fun h =>
      hm_ne_sq (le_antisymm h (Ideal.pow_le_self (by decide)))
    obtain ⟨b, hb_max, hb_sq⟩ := Set.not_subset.mp hm_not_le
    let s₁ : Finset (Ideal S) := mp.filter (fun Q => b ∉ Q)
    let s₂ : Finset (Ideal S) := mp.filter (fun Q => b ∈ Q)
    let J : Ideal S := s₁.inf id
    have hJ_not : ¬ ((J : Set S) ⊆ ⋃ Q ∈ s₂, (Q : Set S)) := by
      intro hsub
      obtain ⟨Q₀, hQ₀s₂, hJle⟩ := (Ideal.subset_union_prime (s := s₂) (f := id) 0 0
        (fun Q hQ _ _ => (hfin.mem_toFinset.mp (Finset.mem_filter.mp hQ).1).1.1)).mp hsub
      have hQ₀_min := hfin.mem_toFinset.mp (Finset.mem_filter.mp hQ₀s₂).1
      have hb_in_Q₀ : b ∈ Q₀ := (Finset.mem_filter.mp hQ₀s₂).2
      obtain ⟨Q₁, hQ₁s₁, hQ₁le⟩ := exists_le_of_finset_inf_le_prime s₁ hQ₀_min.1.1 hJle
      have hQ₁_min := hfin.mem_toFinset.mp (Finset.mem_filter.mp hQ₁s₁).1
      have hb_not_Q₁ : b ∉ Q₁ := (Finset.mem_filter.mp hQ₁s₁).2
      have hQeq : Q₁ = Q₀ := le_antisymm hQ₁le (hQ₀_min.2 hQ₁_min.1 hQ₁le)
      exact hb_not_Q₁ (hQeq ▸ hb_in_Q₀)
    obtain ⟨c, hcJ, hc_not⟩ := Set.not_subset.mp hJ_not
    refine ⟨b + a * c, (maximalIdeal S).add_mem hb_max ((maximalIdeal S).mul_mem_right c ha_max),
      ?_, ?_⟩
    · intro hmem
      have hac : a * c ∈ (maximalIdeal S) ^ 2 := ((maximalIdeal S) ^ 2).mul_mem_right c ha_sq
      have hb_in : b ∈ (maximalIdeal S) ^ 2 := by
        simpa using ((maximalIdeal S) ^ 2).sub_mem hmem hac
      exact hb_sq hb_in
    · intro Q hQ hmem
      have hQmp : Q ∈ mp := hfin.mem_toFinset.mpr hQ
      by_cases hbQ : b ∈ Q
      · have hQs₂ : Q ∈ s₂ := Finset.mem_filter.mpr ⟨hQmp, hbQ⟩
        have hcQ : c ∉ Q := fun hc => hc_not (Set.mem_iUnion₂.mpr ⟨Q, hQs₂, hc⟩)
        have hacQ : a * c ∈ Q := by simpa using Q.sub_mem hmem hbQ
        rcases hQ.1.1.mem_or_mem hacQ with haQ | hcQ'
        · exact ha_min Q hQ haQ
        · exact hcQ hcQ'
      · have hQs₁ : Q ∈ s₁ := Finset.mem_filter.mpr ⟨hQmp, hbQ⟩
        have hcQ : c ∈ Q := (Finset.inf_le (f := id) hQs₁) hcJ
        have hacQ : a * c ∈ Q := Q.mul_mem_left a hcQ
        have hb_in : b ∈ Q := by simpa using Q.sub_mem hmem hacQ
        exact hbQ hb_in

/-- Quotient of a regular local ring `S` of dim `k + 1` by `x ∈ m \ m^2` avoiding minimal primes
is a regular local ring of dim `k`. -/
lemma isRegularLocalRing_quot_span_singleton {S : Type*} [CommRing S] [IsRegularLocalRing S]
    {k : ℕ} (hdim : ringKrullDim S = ((k + 1 : ℕ) : WithBot ℕ∞))
    {x : S} (hx_max : x ∈ maximalIdeal S) (hx_sq : x ∉ (maximalIdeal S) ^ 2)
    (hx_min : ∀ Q ∈ minimalPrimes S, x ∉ Q) :
    ringKrullDim (S ⧸ Ideal.span {x}) = (k : WithBot ℕ∞) ∧
      IsRegularLocalRing (S ⧸ Ideal.span {x}) := by
  classical
  have hnt : Nontrivial (S ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_max))
  have : IsLocalRing (S ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  have hle_k : ringKrullDim (S ⧸ Ideal.span {x}) ≤ (k : WithBot ℕ∞) :=
    ringKrullDim_quot_span_singleton_le_of_notMem_minimalPrimes hdim.le hx_max hx_min
  have hge_k : (k : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span {x}) := by
    have h1 := ringKrullDim_le_ringKrullDim_quot_span_singleton_add_one hx_max
    rw [hdim] at h1
    cases hq : ringKrullDim (S ⧸ Ideal.span {x}) with
    | bot =>
      have hnn := ringKrullDim_nonneg_of_nontrivial (R := S ⧸ Ideal.span {x})
      rw [hq] at hnn
      exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
    | coe v =>
      rw [hq] at h1
      cases v with
      | top => exact WithBot.coe_le_coe.mpr le_top
      | coe m =>
        have h1' : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using h1
        have hnat : k + 1 ≤ m + 1 := by exact_mod_cast h1'
        exact_mod_cast (show k ≤ m by omega)
  have hdim_q : ringKrullDim (S ⧸ Ideal.span {x}) = (k : WithBot ℕ∞) := le_antisymm hle_k hge_k
  -- Bound spanFinrank of maximalIdeal (S ⧸ span {x}) ≤ k via CotangentSpace
  have hfinrank : Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S) = k + 1 := by
    have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
    rw [hdim] at hreg
    exact_mod_cast hreg
  let v₀ : CotangentSpace S := (maximalIdeal S).toCotangent ⟨x, hx_max⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hmem : (⟨x, hx_max⟩ : maximalIdeal S) ∈ LinearMap.ker (maximalIdeal S).toCotangent := h0
    rw [Ideal.toCotangent_eq_zero] at h0
    exact hx_sq h0
  let W : Submodule (IsLocalRing.ResidueField S) (CotangentSpace S) :=
    Submodule.span (IsLocalRing.ResidueField S) {v₀}
  have hW_fin : Module.finrank (IsLocalRing.ResidueField S) W = 1 := finrank_span_singleton hv₀_ne
  have hQ_fin : Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S ⧸ W) = k := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [hW_fin, hfinrank] at h
    omega
  let bQ := Module.finBasisOfFinrankEq (IsLocalRing.ResidueField S) (CotangentSpace S ⧸ W) hQ_fin
  have hlift_v : ∀ i : Fin k, ∃ y : maximalIdeal S,
      Submodule.Quotient.mk ((maximalIdeal S).toCotangent y) = bQ i := by
    intro i
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective W (bQ i)
    obtain ⟨y, rfl⟩ := (maximalIdeal S).toCotangent_surjective v
    exact ⟨y, hv⟩
  choose y hy using hlift_v
  have hspan_cot : Submodule.span (IsLocalRing.ResidueField S)
      ((maximalIdeal S).toCotangent '' (insert ⟨x, hx_max⟩ (Set.range y))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hvQ : Submodule.Quotient.mk (p := W) v ∈
        Submodule.span (IsLocalRing.ResidueField S) (Set.range bQ) := by
      rw [bQ.span_eq]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hvQ
    obtain ⟨c, hc⟩ := hvQ
    let w : CotangentSpace S := ∑ i : Fin k, c i • (maximalIdeal S).toCotangent (y i)
    have hdiff : v - w ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      rw [← hc]
      dsimp only [w]
      rw [Finsupp.sum_fintype c (fun i a => a • bQ i) (fun _ => zero_smul _ _)]
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg (c i • ·) (hy i).symm
    rw [Submodule.mem_span_singleton] at hdiff
    obtain ⟨α, hα⟩ := hdiff
    have hv_eq : v = α • v₀ + w := by rw [hα, sub_add_cancel]
    rw [hv_eq]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.smul_mem _ α (Submodule.subset_span ?_)
      exact ⟨⟨x, hx_max⟩, Set.mem_insert _ _, rfl⟩
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span ?_)
      exact ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩
  have hspan_m : Submodule.span S (insert (⟨x, hx_max⟩ : maximalIdeal S) (Set.range y)) = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
  let s_q : Set (S ⧸ Ideal.span {x}) :=
    Set.range (fun i : Fin k => Ideal.Quotient.mk (Ideal.span {x}) (y i : S))
  have hs_q_eq : Ideal.span s_q = maximalIdeal (S ⧸ Ideal.span {x}) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change Ideal.Quotient.mk (Ideal.span {x}) (y i : S) ∈ maximalIdeal (S ⧸ Ideal.span {x})
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : S ⧸ Ideal.span {x})
      have h1 : Ideal.Quotient.mk (Ideal.span {x}) ((y i : S) * b - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self]
      have hmem_x : (y i : S) * b - 1 ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp h1
      have h1_mem : (1 : S) ∈ maximalIdeal S := by
        have hab : (y i : S) * b ∈ maximalIdeal S := (maximalIdeal S).mul_mem_right b (y i).2
        have hsub : (y i : S) * b - ((y i : S) * b - 1) ∈ maximalIdeal S :=
          (maximalIdeal S).sub_mem hab (((Ideal.span_singleton_le_iff_mem _).mpr hx_max) hmem_x)
        simp at hsub
      exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    · intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have ha_max : a ∈ maximalIdeal S := by
        by_contra hnot
        exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hz))
          ((notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk (Ideal.span {x})))
      have hmem_top : (⟨a, ha_max⟩ : maximalIdeal S) ∈
          Submodule.span S (insert (⟨x, hx_max⟩ : maximalIdeal S) (Set.range y)) := by
        rw [hspan_m]; trivial
      have ha_span : a ∈ Ideal.span (insert x (Set.range (fun i : Fin k => (y i : S)))) := by
        have hmap := Submodule.mem_map_of_mem (f := (maximalIdeal S).subtype) hmem_top
        rw [Submodule.map_span] at hmap
        have h1 : (maximalIdeal S).subtype ⟨a, ha_max⟩ = a := rfl
        rw [h1] at hmap
        convert hmap using 1
        congr 1
        ext t
        simp [Set.mem_image, eq_comm]
      have hmk := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {x})) ha_span
      rw [Ideal.map_span] at hmk
      have himg : Ideal.Quotient.mk (Ideal.span {x}) ''
          insert x (Set.range (fun i : Fin k => (y i : S))) = insert 0 s_q := by
        ext t
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range, s_q]
        constructor
        · rintro ⟨w, hw | ⟨i, rfl⟩, rfl⟩
          · left
            rw [hw]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
          · right; exact ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨x, Or.inl rfl,
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))⟩
          · exact ⟨(y i : S), Or.inr ⟨i, rfl⟩, rfl⟩
      rw [himg, Ideal.span_insert_zero] at hmk
      exact hmk
  have hsf_le : (maximalIdeal (S ⧸ Ideal.span {x})).spanFinrank ≤ k := by
    rw [← hs_q_eq]
    have hfin_sq : s_q.Finite := Set.finite_range _
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := S ⧸ Ideal.span {x}) hfin_sq
    have h2 : s_q.ncard ≤ k := by
      calc s_q.ncard ≤ (Set.univ : Set (Fin k)).ncard := by
            simpa [s_q, Set.image_univ] using
              Set.ncard_image_le (Set.toFinite (Set.univ : Set (Fin k)))
        _ = k := by simp
    exact h1.trans h2
  refine ⟨hdim_q, IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (S ⧸ Ideal.span {x}) ?_⟩
  rw [hdim_q]
  exact_mod_cast hsf_le

/-- Every regular local ring `S` of finite dimension `k` is an integral domain and has an
`S`-regular sequence of length `k`. -/
lemma isRegularLocalRing_isDomain_and_exists_regular :
    ∀ (k : ℕ) {S : Type*} [CommRing S] [IsRegularLocalRing S],
      ringKrullDim S = (k : WithBot ℕ∞) →
      IsDomain S ∧ ∃ rs : List S, IsRegular S rs ∧ rs.length = k := by
  intro k
  induction k with
  | zero =>
    intro S _ _ hdim
    have hsf0 : (maximalIdeal S).spanFinrank = 0 := by
      have h := (isRegularLocalRing_iff S).mp inferInstance
      rw [hdim] at h
      exact_mod_cast h
    have hfin0 : Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S) = 0 := by
      have h := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
      rw [hdim] at h
      exact_mod_cast h
    have hsub : Subsingleton (CotangentSpace S) :=
      Module.finrank_zero_iff.mp hfin0
    have hfield : IsField S := subsingleton_cotangentSpace_iff.mp hsub
    exact ⟨hfield.isDomain, [], IsRegular.nil S S, rfl⟩
  | succ k ih =>
    intro S _ _ hdim
    obtain ⟨x, hx_max, hx_sq, hx_min⟩ :=
      exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes hdim
    obtain ⟨hdim_q, hreg_q⟩ :=
      isRegularLocalRing_quot_span_singleton hdim hx_max hx_sq hx_min
    obtain ⟨hdom_q, rs', hrs'_reg, hrs'_len⟩ := ih (S := S ⧸ Ideal.span {x}) hdim_q
    have hspan_prime : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hdom_q
    -- Show S is a domain by Nakayama on a minimal prime Q ≤ span {x}
    have hdom_S : IsDomain S := by
      obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le (J := Ideal.span {x}) bot_le
      have hQ_eq : Q ≤ maximalIdeal S • Q := by
        intro y hy
        have hy_span : y ∈ Ideal.span {x} := hQ_le hy
        rw [Ideal.mem_span_singleton] at hy_span
        obtain ⟨z, rfl⟩ := hy_span
        have hzQ : z ∈ Q := by
          rcases hQ_min.1.1.mem_or_mem hy with hxQ | hzQ
          · exact absurd hxQ (hx_min Q hQ_min)
          · exact hzQ
        exact Submodule.smul_mem_smul hx_max hzQ
      have hQ_bot : Q = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) Q
          (IsNoetherian.noetherian Q) hQ_eq
          (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
      have hbot_prime : (⊥ : Ideal S).IsPrime := hQ_bot ▸ hQ_min.1.1
      have : NoZeroDivisors S := ⟨fun {a b} hab => by
        have hmem : a * b ∈ (⊥ : Ideal S) := Ideal.mem_bot.mpr hab
        rcases hbot_prime.mem_or_mem hmem with ha | hb
        · exact Or.inl (Ideal.mem_bot.mp ha)
        · exact Or.inr (Ideal.mem_bot.mp hb)⟩
      exact NoZeroDivisors.to_isDomain S
    -- Lift rs' to S and prepend x
    have hx_ne : x ≠ 0 := by
      intro h0; exact hx_sq (h0 ▸ ((maximalIdeal S) ^ 2).zero_mem)
    have hx_reg : IsSMulRegular S x := fun a b hab => (mul_right_inj' hx_ne).mp hab
    choose lift hlift using Ideal.Quotient.mk_surjective (I := Ideal.span {x})
    let l : List S := rs'.map lift
    have hl_map : l.map (Ideal.Quotient.mk (Ideal.span {x})) = rs' := by
      simp only [l, List.map_map]
      conv_rhs => rw [← List.map_id rs']
      exact List.map_congr_left fun y _ => hlift y
    have hl_mod : IsRegular (S ⧸ Ideal.span {x}) l := by
      have hrel : List.Forall₂ (fun (r : S) (s : S ⧸ Ideal.span {x}) =>
          ∀ y : S ⧸ Ideal.span {x}, r • y = s • y) l rs' := by
        rw [← hl_map]
        exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ _ => rfl)
      exact ((AddEquiv.refl (S ⧸ Ideal.span {x})).isRegular_congr hrel).mpr hrs'_reg
    have hspan_eq : x • (⊤ : Submodule S S) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul]; simp
    let e : QuotSMulTop x S ≃ₗ[S] (S ⧸ Ideal.span {x}) := Submodule.quotEquivOfEq _ _ hspan_eq
    have hl_quot : IsRegular (QuotSMulTop x S) l := (e.isRegular_congr l).mpr hl_mod
    refine ⟨hdom_S, x :: l, (isRegular_cons_iff S x l).mpr ⟨hx_reg, hl_quot⟩, ?_⟩
    simp [l, hrs'_len]

section CotangentExact

/-- The conormal subspace of an ideal `J ≤ maximalIdeal S` in `CotangentSpace S`. -/
noncomputable def localConormal {S : Type*} [CommRing S] [IsLocalRing S] (J : Ideal S) :
    Submodule (IsLocalRing.ResidueField S) (CotangentSpace S) :=
  Submodule.span (IsLocalRing.ResidueField S)
    { v : CotangentSpace S |
      ∃ x : maximalIdeal S, (x : S) ∈ J ∧ (maximalIdeal S).toCotangent x = v }

/-- Cotangent-space dimension identity for a quotient `S ⧸ J` of a Noetherian local ring `S`. -/
lemma finrank_cotangentSpace_quot_add {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] (J : Ideal S) (hJ : J ≤ maximalIdeal S) [IsLocalRing (S ⧸ J)] :
    Module.finrank (IsLocalRing.ResidueField (S ⧸ J)) (CotangentSpace (S ⧸ J)) +
      Module.finrank (IsLocalRing.ResidueField S) (localConormal J) =
    Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S) := by
  -- Residue field isomorphism IsLocalRing.ResidueField S ≃+* IsLocalRing.ResidueField (S ⧸ J)
  have hmax_map : (maximalIdeal S).map (Ideal.Quotient.mk J) = maximalIdeal (S ⧸ J) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Ideal.Quotient.mk J a ∈ maximalIdeal (S ⧸ J)
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : S ⧸ J)
      have h1 : a * b - 1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self])
      have h1_mem : (1 : S) ∈ maximalIdeal S := by
        simpa using (maximalIdeal S).sub_mem ((maximalIdeal S).mul_mem_right b ha) (hJ h1)
      exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    · intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have ha : a ∈ maximalIdeal S := by
        by_contra hnot
        exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hz))
          ((notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk J))
      exact Ideal.mem_map_of_mem _ ha
  let eRes : IsLocalRing.ResidueField S ≃+* IsLocalRing.ResidueField (S ⧸ J) :=
    (DoubleQuot.quotQuotEquivQuotOfLE hJ).symm.trans (Ideal.quotEquivOfEq hmax_map)
  have : RingHomInvPair eRes.toRingHom eRes.symm.toRingHom :=
    ⟨RingHom.ext eRes.symm_apply_apply, RingHom.ext eRes.apply_symm_apply⟩
  have : RingHomInvPair eRes.symm.toRingHom eRes.toRingHom :=
    ⟨RingHom.ext eRes.apply_symm_apply, RingHom.ext eRes.symm_apply_apply⟩
  -- Define semilinear map φ : CotangentSpace S →ₛₗ[eRes] CotangentSpace (S ⧸ J)
  let mkM : maximalIdeal S →ₗ[S] maximalIdeal (S ⧸ J) :=
    { toFun := fun x => ⟨Ideal.Quotient.mk J x.1, hmax_map ▸ Ideal.mem_map_of_mem _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext (map_mul _ _ _) }
  let raw : maximalIdeal S →ₗ[S] CotangentSpace (S ⧸ J) :=
    { toFun := fun x => (maximalIdeal (S ⧸ J)).toCotangent (mkM x)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        change (maximalIdeal (S ⧸ J)).toCotangent (Ideal.Quotient.mk J r • mkM x) = _
        rw [map_smul]
        rfl }
  have hker_sq : LinearMap.ker (maximalIdeal S).toCotangent ≤ LinearMap.ker raw := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Ideal.toCotangent_eq_zero] at hx
    change (maximalIdeal (S ⧸ J)).toCotangent (mkM x) = 0
    rw [Ideal.toCotangent_eq_zero]
    change Ideal.Quotient.mk J x.1 ∈ (maximalIdeal (S ⧸ J)) ^ 2
    rw [← hmax_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  let eCot := (maximalIdeal S).toCotangent.quotKerEquivOfSurjective
    (maximalIdeal S).toCotangent_surjective
  let φS : CotangentSpace S →ₗ[S] CotangentSpace (S ⧸ J) :=
    (Submodule.liftQ _ raw hker_sq).comp eCot.symm.toLinearMap
  have hφS_apply : ∀ x : maximalIdeal S,
      φS ((maximalIdeal S).toCotangent x) = (maximalIdeal (S ⧸ J)).toCotangent (mkM x) := by
    intro x
    change Submodule.liftQ _ raw hker_sq (eCot.symm ((maximalIdeal S).toCotangent x)) = raw x
    have hsym : eCot.symm ((maximalIdeal S).toCotangent x) = Submodule.Quotient.mk x :=
      eCot.symm_apply_eq.mpr rfl
    rw [hsym, Submodule.liftQ_apply]
  let φ : CotangentSpace S →ₛₗ[eRes.toRingHom] CotangentSpace (S ⧸ J) :=
    { φS with
      map_smul' := fun c v => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := (maximalIdeal S).toCotangent_surjective v
        change φS (r • (maximalIdeal S).toCotangent x) =
          eRes (Ideal.Quotient.mk (maximalIdeal S) r) • φS ((maximalIdeal S).toCotangent x)
        rw [map_smul, hφS_apply]
        rfl }
  have hφ_surj : Function.Surjective φ := by
    intro w
    obtain ⟨⟨z, hz⟩, rfl⟩ := (maximalIdeal (S ⧸ J)).toCotangent_surjective w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ maximalIdeal S := by
      by_contra hnot
      exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hz))
        ((notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk J))
    exact ⟨(maximalIdeal S).toCotangent ⟨a, ha⟩, hφS_apply ⟨a, ha⟩⟩
  have hker_φ : LinearMap.ker φ = localConormal J := by
    apply le_antisymm
    · intro v hv
      obtain ⟨x, rfl⟩ := (maximalIdeal S).toCotangent_surjective v
      rw [LinearMap.mem_ker] at hv
      change φS ((maximalIdeal S).toCotangent x) = 0 at hv
      rw [hφS_apply] at hv
      rw [Ideal.toCotangent_eq_zero] at hv
      change Ideal.Quotient.mk J x.1 ∈ (maximalIdeal (S ⧸ J)) ^ 2 at hv
      rw [← hmax_map, ← Ideal.map_pow] at hv
      have hcom := Ideal.comap_map_of_surjective (Ideal.Quotient.mk J)
        Ideal.Quotient.mk_surjective ((maximalIdeal S) ^ 2)
      have hx_mem : x.1 ∈ ((maximalIdeal S) ^ 2) ⊔ J := by
        rw [← Ideal.mk_ker (I := J), RingHom.ker_eq_comap_bot, ← hcom]
        exact hv
      rw [Submodule.mem_sup] at hx_mem
      obtain ⟨u, hu, j, hj, huj⟩ := hx_mem
      have hu_max : u ∈ maximalIdeal S := Ideal.pow_le_self (by decide) hu
      have hj_max : j ∈ maximalIdeal S := hJ hj
      have hx_eq : x = ⟨u, hu_max⟩ + ⟨j, hj_max⟩ := Subtype.ext huj.symm
      rw [hx_eq, map_add, (Ideal.toCotangent_eq_zero _ _).mpr hu, zero_add]
      exact Submodule.subset_span ⟨⟨j, hj_max⟩, hj, rfl⟩
    · rw [localConormal, Submodule.span_le]
      rintro _ ⟨x, hxJ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change φS ((maximalIdeal S).toCotangent x) = 0
      rw [hφS_apply]
      rw [Ideal.toCotangent_eq_zero]
      change Ideal.Quotient.mk J x.1 ∈ (maximalIdeal (S ⧸ J)) ^ 2
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxJ]
      exact ((maximalIdeal (S ⧸ J)) ^ 2).zero_mem
  let φQ : (CotangentSpace S ⧸ localConormal J) →ₛₗ[eRes.toRingHom] CotangentSpace (S ⧸ J) :=
    Submodule.liftQ (localConormal J) φ hker_φ.ge
  have hφQ_bij : Function.Bijective φQ := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      have hv : v ∈ LinearMap.ker φ := hz
      rw [hker_φ] at hv
      exact (Submodule.Quotient.mk_eq_zero _).mpr hv
    · intro w
      obtain ⟨v, rfl⟩ := hφ_surj w
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  let eQuot : (CotangentSpace S ⧸ localConormal J) ≃ₛₗ[eRes.toRingHom] CotangentSpace (S ⧸ J) :=
    LinearEquiv.ofBijective φQ hφQ_bij
  let b := Module.finBasis (IsLocalRing.ResidueField S) (CotangentSpace S ⧸ localConormal J)
  have hli : LinearIndependent (IsLocalRing.ResidueField (S ⧸ J)) (fun i => eQuot (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i, eRes.symm (g i) • b i = 0 := by
      apply eQuot.injective
      rw [map_sum, map_zero]
      convert hg using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eQuot.map_smulₛₗ]
      simp
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => eRes.symm (g i)) hg'
    intro i
    have := h0 i
    simpa using congrArg eRes this
  have hsp : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField (S ⧸ J))
      (Set.range (fun i => eQuot (b i))) := by
    intro w _
    have hmem : eQuot.symm w ∈ Submodule.span (IsLocalRing.ResidueField S) (Set.range b) := by
      rw [b.span_eq]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hw : w = ∑ i, eRes (c i) • eQuot (b i) := by
      have h1 := congrArg eQuot hc
      rw [eQuot.apply_symm_apply, Finsupp.sum_fintype c (fun i a => a • b i)
        (fun _ => zero_smul _ _), map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eQuot.map_smulₛₗ]; rfl
    rw [hw]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (eRes (c i))
      (Submodule.subset_span ⟨i, rfl⟩)
  have hfin_eq : Module.finrank (IsLocalRing.ResidueField (S ⧸ J)) (CotangentSpace (S ⧸ J)) =
      Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S ⧸ localConormal J) := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  rw [hfin_eq]
  exact Submodule.finrank_quotient_add_finrank (localConormal J)

/-- If `S` is a regular local ring of dimension `d` and `J ≤ maximalIdeal S` gives a regular local
quotient `S ⧸ J` of dimension `d - c`, then `localConormal J` has dimension `c` and `J` is
generated by `c` elements. -/
lemma exists_list_eq_of_isRegularLocalRing_quot {S : Type*} [CommRing S] [IsRegularLocalRing S]
    {d c : ℕ} (hc : c ≤ d) (hdimS : ringKrullDim S = (d : WithBot ℕ∞))
    (J : Ideal S) (hJ : J ≤ maximalIdeal S) (hregJ : IsRegularLocalRing (S ⧸ J))
    (hdimJ : ringKrullDim (S ⧸ J) = ((d - c : ℕ) : WithBot ℕ∞)) :
    Module.finrank (IsLocalRing.ResidueField S) (localConormal J) = c ∧
      ∃ l : List S, l.length = c ∧ Ideal.ofList l = J := by
  have hnt : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (fun htop =>
    (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (htop ▸ hJ)))
  have : IsLocalRing (S ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hfinS : Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S) = d := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
    rw [hdimS] at h; exact_mod_cast h
  have hfinJ : Module.finrank (IsLocalRing.ResidueField (S ⧸ J)) (CotangentSpace (S ⧸ J)) =
      d - c := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (S ⧸ J)).mp hregJ
    rw [hdimJ] at h; exact_mod_cast h
  have hadd := finrank_cotangentSpace_quot_add J hJ
  rw [hfinS, hfinJ] at hadd
  have hfinW : Module.finrank (IsLocalRing.ResidueField S) (localConormal J) = c := by omega
  refine ⟨hfinW, ?_⟩
  -- Pick c elements of J whose images form a basis of localConormal J
  let bW := Module.finBasisOfFinrankEq (IsLocalRing.ResidueField S) (localConormal J) hfinW
  have hmem_set : ∀ w : localConormal J,
      ∃ x : maximalIdeal S, (x : S) ∈ J ∧ (maximalIdeal S).toCotangent x = w.1 := by
    intro w
    have hw : w.1 ∈ Submodule.map ((maximalIdeal S).toCotangent)
        (Submodule.comap (maximalIdeal S).subtype J) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ w.2
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ h₁ h₂; exact Submodule.add_mem _ h₁ h₂
      · intro α u _ hu
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective α
        exact Submodule.smul_mem _ r hu
    obtain ⟨x, hx, hxw⟩ := hw
    exact ⟨x, hx, hxw⟩
  choose f hfJ hfcot using fun i : Fin c => hmem_set (bW i)
  let l : List S := List.ofFn (fun i : Fin c => (f i : S))
  let J₀ : Ideal S := Ideal.ofList l
  have hJ₀_le : J₀ ≤ J := by
    change Ideal.span { a | a ∈ l } ≤ J
    rw [Ideal.span_le]
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hfJ i
  have hcon_eq : localConormal J₀ = localConormal J := by
    apply le_antisymm
    · rw [localConormal, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨x, hJ₀_le hx, rfl⟩
    · intro v hv
      have hvb : (⟨v, hv⟩ : localConormal J) ∈
          Submodule.span (IsLocalRing.ResidueField S) (Set.range bW) := by
        rw [bW.span_eq]; trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hvb
      obtain ⟨α, hα⟩ := hvb
      have hv_eq : v = ∑ i : Fin c, α i • (bW i : CotangentSpace S) := by
        have := congrArg Subtype.val hα
        rw [Finsupp.sum_fintype α (fun i a => a • bW i) (fun _ => zero_smul _ _)] at this
        simpa using this.symm
      rw [hv_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (α i) ?_
      rw [← hfcot i]
      refine Submodule.subset_span ⟨f i, ?_, rfl⟩
      exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hJ₀_max : J₀ ≤ maximalIdeal S := hJ₀_le.trans hJ
  have hnt₀ : Nontrivial (S ⧸ J₀) := Ideal.Quotient.nontrivial_iff.mpr (fun htop =>
    (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (htop ▸ hJ₀_max)))
  have : IsLocalRing (S ⧸ J₀) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective
  have hfinJ₀ : Module.finrank (IsLocalRing.ResidueField (S ⧸ J₀)) (CotangentSpace (S ⧸ J₀)) =
      d - c := by
    have h := finrank_cotangentSpace_quot_add J₀ hJ₀_max
    rw [hcon_eq, hfinW, hfinS] at h
    omega
  have hdimJ₀_ge : ((d - c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ J₀) := by
    rw [← hdimJ]
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJ₀_le)
  have hdimJ₀_le : ringKrullDim (S ⧸ J₀) ≤ ((d - c : ℕ) : WithBot ℕ∞) := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (S ⧸ J₀)
    have h2 : ((maximalIdeal (S ⧸ J₀)).spanFinrank : ℕ) =
        Module.finrank (IsLocalRing.ResidueField (S ⧸ J₀)) (CotangentSpace (S ⧸ J₀)) := by
      have hr := IsLocalRing.rank_cotangentSpace_eq_spanrank_maximalIdeal_of_fg
        (IsNoetherian.noetherian (maximalIdeal (S ⧸ J₀)))
      rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr
        (IsNoetherian.noetherian (maximalIdeal (S ⧸ J₀)))] at hr
      rw [Module.finrank, hr, Cardinal.toNat_natCast]
    rw [h2, hfinJ₀] at h1
    exact h1
  have hdimJ₀ : ringKrullDim (S ⧸ J₀) = ((d - c : ℕ) : WithBot ℕ∞) :=
    le_antisymm hdimJ₀_le hdimJ₀_ge
  have hregJ₀ : IsRegularLocalRing (S ⧸ J₀) := by
    rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hfinJ₀, hdimJ₀]
  obtain ⟨hdomJ₀, _⟩ := isRegularLocalRing_isDomain_and_exists_regular (d - c) (S := S ⧸ J₀) hdimJ₀
  have hJ₀_prime : J₀.IsPrime := (Ideal.Quotient.isDomain_iff_prime J₀).mp hdomJ₀
  have hJ_prime : J.IsPrime := by
    obtain ⟨hdomJ, _⟩ := isRegularLocalRing_isDomain_and_exists_regular (d - c) (S := S ⧸ J) hdimJ
    exact (Ideal.Quotient.isDomain_iff_prime J).mp hdomJ
  have hJ₀_eq : J₀ = J := by
    refine le_antisymm hJ₀_le ?_
    by_contra hnot
    have hlt : J₀ < J := lt_of_le_of_ne hJ₀_le (fun heq => hnot heq.ge)
    -- Contradiction since dim(S / J) + 1 ≤ dim(S / J₀)
    have hdim_lt : ringKrullDim (S ⧸ J) + 1 ≤ ringKrullDim (S ⧸ J₀) := by
      have : Nonempty (PrimeSpectrum (S ⧸ J)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
      have : Nonempty (PrimeSpectrum (S ⧸ J₀)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt₀
      rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add]
      refine iSup_le fun p => ?_
      let g : S ⧸ J₀ →+* S ⧸ J := Ideal.Quotient.factor hlt.le
      have hg_surj : Function.Surjective g := Ideal.Quotient.factor_surjective hlt.le
      let q₀ : LTSeries (PrimeSpectrum (S ⧸ J₀)) :=
        p.map (PrimeSpectrum.comap g) (fun a b hab => by
          refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
          intro heq
          apply hab.ne
          apply PrimeSpectrum.ext
          exact Ideal.comap_injective_of_surjective g hg_surj (congrArg PrimeSpectrum.asIdeal heq))
      let bot0 : PrimeSpectrum (S ⧸ J₀) := ⟨⊥, Ideal.isPrime_bot⟩
      have hbot_lt : bot0 < q₀.head := by
        refine lt_of_le_of_ne bot_le ?_
        intro heq
        obtain ⟨y, hyJ, hyJ₀⟩ := Set.not_subset.mp (not_le_of_gt hlt)
        have hmem : Ideal.Quotient.mk J₀ y ∈ (q₀.head).asIdeal := by
          change g (Ideal.Quotient.mk J₀ y) ∈ (p.head).asIdeal
          have h0 : g (Ideal.Quotient.mk J₀ y) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hyJ
          rw [h0]; exact (p.head).asIdeal.zero_mem
        have hmem_bot : Ideal.Quotient.mk J₀ y ∈ (⊥ : Ideal (S ⧸ J₀)) := by
          rw [show (⊥ : Ideal (S ⧸ J₀)) = bot0.asIdeal from rfl, heq]; exact hmem
        exact hyJ₀ (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hmem_bot))
      have hlen_eq : (q₀.cons bot0 hbot_lt).length = p.length + 1 := by simp [q₀]; rfl
      rw [← Nat.cast_one, ← Nat.cast_add, ← hlen_eq]
      exact le_iSup (fun r : LTSeries (PrimeSpectrum (S ⧸ J₀)) => (r.length : ℕ∞))
        (q₀.cons bot0 hbot_lt)
    rw [hdimJ, hdimJ₀] at hdim_lt
    have hbad : (d - c) + 1 ≤ d - c := by
      have : (((d - c) + 1 : ℕ) : WithBot ℕ∞) ≤ ((d - c : ℕ) : WithBot ℕ∞) := by
        simpa [Nat.cast_add] using hdim_lt
      exact_mod_cast this
    omega
  exact ⟨l, by simp [l], hJ₀_eq⟩

/-- Transversal intersection in a regular local ring `S`: if `S ⧸ J₁` and `S ⧸ J₂` are regular
local rings of dims `d - c₁`, `d - c₂` and `localConormal J₁ ⊓ localConormal J₂ = ⊥`, then
`S ⧸ (J₁ ⊔ J₂)` is a regular local ring (hence a domain!) of dimension `d - (c₁ + c₂)`. -/
lemma isRegularLocalRing_quot_sup_of_disjoint {S : Type*} [CommRing S] [IsRegularLocalRing S]
    {d c₁ c₂ : ℕ} (hc₁ : c₁ ≤ d) (hc₂ : c₂ ≤ d)
    (hdimS : ringKrullDim S = (d : WithBot ℕ∞))
    (J₁ J₂ : Ideal S) (hJ₁ : J₁ ≤ maximalIdeal S) (hJ₂ : J₂ ≤ maximalIdeal S)
    (hreg₁ : IsRegularLocalRing (S ⧸ J₁)) (hreg₂ : IsRegularLocalRing (S ⧸ J₂))
    (hdim₁ : ringKrullDim (S ⧸ J₁) = ((d - c₁ : ℕ) : WithBot ℕ∞))
    (hdim₂ : ringKrullDim (S ⧸ J₂) = ((d - c₂ : ℕ) : WithBot ℕ∞))
    (hdisj : localConormal J₁ ⊓ localConormal J₂ = ⊥) :
    c₁ + c₂ ≤ d ∧
      ringKrullDim (S ⧸ (J₁ ⊔ J₂)) = ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) ∧
      IsRegularLocalRing (S ⧸ (J₁ ⊔ J₂)) ∧ IsDomain (S ⧸ (J₁ ⊔ J₂)) := by
  obtain ⟨hfinW₁, l₁, hl₁_len, hl₁_eq⟩ :=
    exists_list_eq_of_isRegularLocalRing_quot hc₁ hdimS J₁ hJ₁ hreg₁ hdim₁
  obtain ⟨hfinW₂, l₂, hl₂_len, hl₂_eq⟩ :=
    exists_list_eq_of_isRegularLocalRing_quot hc₂ hdimS J₂ hJ₂ hreg₂ hdim₂
  have hsup_max : J₁ ⊔ J₂ ≤ maximalIdeal S := sup_le hJ₁ hJ₂
  have hnt : Nontrivial (S ⧸ (J₁ ⊔ J₂)) := Ideal.Quotient.nontrivial_iff.mpr (fun htop =>
    (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (htop ▸ hsup_max)))
  have : IsLocalRing (S ⧸ (J₁ ⊔ J₂)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (J₁ ⊔ J₂)) Ideal.Quotient.mk_surjective
  have hcon_sup : localConormal (J₁ ⊔ J₂) = localConormal J₁ ⊔ localConormal J₂ := by
    apply le_antisymm
    · rw [localConormal, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_sup] at hx
      obtain ⟨a, ha, b, hb, hab⟩ := hx
      have ha_max : a ∈ maximalIdeal S := hJ₁ ha
      have hb_max : b ∈ maximalIdeal S := hJ₂ hb
      have hx_eq : x = ⟨a, ha_max⟩ + ⟨b, hb_max⟩ := Subtype.ext hab.symm
      rw [hx_eq, map_add]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨⟨a, ha_max⟩, ha, rfl⟩)
        (Submodule.subset_span ⟨⟨b, hb_max⟩, hb, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [localConormal, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.subset_span ⟨x, Ideal.mem_sup_left hx, rfl⟩
      · rw [localConormal, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.subset_span ⟨x, Ideal.mem_sup_right hx, rfl⟩
  have hfinWsup : Module.finrank (IsLocalRing.ResidueField S) (localConormal (J₁ ⊔ J₂)) =
      c₁ + c₂ := by
    rw [hcon_sup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (localConormal J₁) (localConormal J₂)
    rw [hdisj, finrank_bot, add_zero, hfinW₁, hfinW₂] at h
    exact h
  have hfinS : Module.finrank (IsLocalRing.ResidueField S) (CotangentSpace S) = d := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
    rw [hdimS] at h; exact_mod_cast h
  have hadd := finrank_cotangentSpace_quot_add (J₁ ⊔ J₂) hsup_max
  rw [hfinWsup, hfinS] at hadd
  have hc_le : c₁ + c₂ ≤ d := by omega
  have hfin_q : Module.finrank (IsLocalRing.ResidueField (S ⧸ (J₁ ⊔ J₂)))
      (CotangentSpace (S ⧸ (J₁ ⊔ J₂))) = d - (c₁ + c₂) := by omega
  have hdim_ge : ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ (J₁ ⊔ J₂)) := by
    have hofList : Ideal.ofList (l₁ ++ l₂) = J₁ ⊔ J₂ := by
      rw [Ideal.ofList_append, hl₁_eq, hl₂_eq]
    have hmem : ∀ a ∈ l₁ ++ l₂, a ∈ maximalIdeal S := fun a ha =>
      hsup_max (hofList ▸ Ideal.subset_span ha)
    have hkrull := ringKrullDim_le_ringKrullDim_quot_ofList_add_length (l₁ ++ l₂) hmem
    rw [hdimS, hofList, List.length_append, hl₁_len, hl₂_len] at hkrull
    cases hq : ringKrullDim (S ⧸ (J₁ ⊔ J₂)) with
    | bot =>
      have hnn := ringKrullDim_nonneg_of_nontrivial (R := S ⧸ (J₁ ⊔ J₂))
      rw [hq] at hnn
      exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
    | coe v =>
      rw [hq] at hkrull
      cases v with
      | top => exact WithBot.coe_le_coe.mpr le_top
      | coe m =>
        have hk' : (d : WithBot ℕ∞) ≤ ((m + (c₁ + c₂) : ℕ) : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using hkrull
        have hnat : d ≤ m + (c₁ + c₂) := by exact_mod_cast hk'
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (show d - (c₁ + c₂) ≤ m by omega))
  have hdim_le : ringKrullDim (S ⧸ (J₁ ⊔ J₂)) ≤ ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (S ⧸ (J₁ ⊔ J₂))
    have h2 : ((maximalIdeal (S ⧸ (J₁ ⊔ J₂))).spanFinrank : ℕ) =
        Module.finrank (IsLocalRing.ResidueField (S ⧸ (J₁ ⊔ J₂)))
          (CotangentSpace (S ⧸ (J₁ ⊔ J₂))) := by
      have hr := IsLocalRing.rank_cotangentSpace_eq_spanrank_maximalIdeal_of_fg
        (IsNoetherian.noetherian (maximalIdeal (S ⧸ (J₁ ⊔ J₂))))
      rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr
        (IsNoetherian.noetherian (maximalIdeal (S ⧸ (J₁ ⊔ J₂))))] at hr
      rw [Module.finrank, hr, Cardinal.toNat_natCast]
    rw [h2, hfin_q] at h1
    exact h1
  have hdim_q : ringKrullDim (S ⧸ (J₁ ⊔ J₂)) = ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) :=
    le_antisymm hdim_le hdim_ge
  have hreg_q : IsRegularLocalRing (S ⧸ (J₁ ⊔ J₂)) := by
    rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hfin_q, hdim_q]
  obtain ⟨hdom_q, _⟩ :=
    isRegularLocalRing_isDomain_and_exists_regular (d - (c₁ + c₂)) (S := S ⧸ (J₁ ⊔ J₂)) hdim_q
  exact ⟨hc_le, hdim_q, hreg_q, hdom_q⟩

end CotangentExact



/-- Prepending a strictly smaller prime increases quotient Krull dimension by at least 1. -/
lemma ringKrullDim_quotient_succ_le_of_lt {S : Type*} [CommRing S] {P Q : Ideal S}
    [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P < Q) :
    ringKrullDim (S ⧸ Q) + 1 ≤ ringKrullDim (S ⧸ P) := by
  have : Nontrivial (S ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  have : Nontrivial (S ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have : Nonempty (PrimeSpectrum (S ⧸ Q)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have : Nonempty (PrimeSpectrum (S ⧸ P)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add]
  refine iSup_le fun p => ?_
  let f : S ⧸ P →+* S ⧸ Q := Ideal.Quotient.factor hPQ.le
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hPQ.le
  let q₀ : LTSeries (PrimeSpectrum (S ⧸ P)) :=
    p.map (PrimeSpectrum.comap f) (fun a b hab => by
      refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
      intro heq
      apply hab.ne
      apply PrimeSpectrum.ext
      exact Ideal.comap_injective_of_surjective f hf_surj (congrArg PrimeSpectrum.asIdeal heq))
  let botP : PrimeSpectrum (S ⧸ P) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_lt : botP < q₀.head := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    obtain ⟨y, hyQ, hyP⟩ := Set.not_subset.mp (not_le_of_gt hPQ)
    have hmem : Ideal.Quotient.mk P y ∈ (q₀.head).asIdeal := by
      change f (Ideal.Quotient.mk P y) ∈ (p.head).asIdeal
      have h0 : f (Ideal.Quotient.mk P y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hyQ
      rw [h0]
      exact (p.head).asIdeal.zero_mem
    have hmem_bot : Ideal.Quotient.mk P y ∈ (⊥ : Ideal (S ⧸ P)) := by
      rw [show (⊥ : Ideal (S ⧸ P)) = botP.asIdeal from rfl, heq]
      exact hmem
    exact hyP (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hmem_bot))
  have hlen_eq : (q₀.cons botP hbot_lt).length = p.length + 1 := by simp [q₀]; rfl
  rw [← Nat.cast_one, ← Nat.cast_add, ← hlen_eq]
  exact le_iSup (fun r : LTSeries (PrimeSpectrum (S ⧸ P)) => (r.length : ℕ∞))
    (q₀.cons botP hbot_lt)

/-- Matsumura Theorem 17.2: if `rs` is an `M`-regular sequence on a finitely generated module `M`
over a Noetherian local ring `S`, then `rs.length ≤ ringKrullDim (S ⧸ P)` for every
`P ∈ associatedPrimes S M`. -/
lemma length_le_ringKrullDim_quotient_of_mem_associatedPrimes {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] :
    ∀ (rs : List S) {M : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M],
      IsRegular M rs → ∀ P ∈ associatedPrimes S M,
        (rs.length : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
  intro rs
  induction rs with
  | nil =>
    intro M _ _ _ _ P hP
    have hP_prime : P.IsPrime := hP.isPrime
    have : Nontrivial (S ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
    simpa using (ringKrullDim_nonneg_of_nontrivial (R := S ⧸ P))
  | cons x rs' ih =>
    intro M _ _ _ hreg P hP
    have hP_prime : P.IsPrime := hP.isPrime
    obtain ⟨hx_reg, hreg'⟩ := (isRegular_cons_iff M x rs').mp hreg
    have hx_max : x ∈ maximalIdeal S := by
      by_contra hnot
      have hu : IsUnit x := notMem_maximalIdeal.mp hnot
      have hsub : Subsingleton (QuotSMulTop x M) := by
        rw [QuotSMulTop, Submodule.Quotient.subsingleton_iff]
        rw [eq_top_iff]
        intro m _
        obtain ⟨u, rfl⟩ := hu
        rw [Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨(↑u⁻¹ : S) • m, Submodule.mem_top, by rw [← mul_smul, Units.mul_inv, one_smul]⟩
      have hnt : Nontrivial (QuotSMulTop x M) := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        apply hreg'.2
        apply Subsingleton.elim
      exact not_subsingleton (QuotSMulTop x M) hsub
    let N : Submodule S M :=
      { carrier := { y : M | ∀ a ∈ P, a • y = 0 }
        add_mem' := fun hy hz a ha => by rw [smul_add, hy a ha, hz a ha, add_zero]
        zero_mem' := fun _ _ => smul_zero _
        smul_mem' := fun r y hy a ha => by rw [smul_comm, hy a ha, smul_zero] }
    have hN_ne : N ≠ ⊥ := by
      obtain ⟨_, y, hy⟩ := isAssociatedPrime_iff.mp hP
      intro hbot
      have hyN : y ∈ N := by
        intro a ha
        rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
        exact ha
      have hy0 : y = 0 := by
        rw [hbot] at hyN
        exact hyN
      rw [hy0] at hy
      have htop : P = ⊤ := by
        rw [hy, eq_top_iff]
        intro a _
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
        exact smul_zero a
      exact hP_prime.ne_top htop
    have hN_not_le : ¬ (N ≤ x • (⊤ : Submodule S M)) := by
      intro hle
      have hN_smul : N ≤ x • N := by
        intro y hy
        have hmem : y ∈ x • (⊤ : Submodule S M) := hle hy
        rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
        obtain ⟨z, _, hxz⟩ := hmem
        have hzN : z ∈ N := by
          intro a ha
          apply hx_reg
          dsimp only
          rw [smul_zero, smul_comm, hxz]
          exact hy a ha
        rw [Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨z, hzN, hxz⟩
      have hN_le_max : N ≤ maximalIdeal S • N :=
        hN_smul.trans (by
          intro y hy
          rw [Submodule.mem_smul_pointwise_iff_exists] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          exact Submodule.smul_mem_smul hx_max hz)
      exact hN_ne (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) N
        (IsNoetherian.noetherian N) hN_le_max
        (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge)
    obtain ⟨y, hyN, hy_not⟩ := Set.not_subset.mp hN_not_le
    let ybar : QuotSMulTop x M := Submodule.Quotient.mk y
    have hybar_ne : ybar ≠ 0 := by
      intro h0
      exact hy_not ((Submodule.Quotient.mk_eq_zero _).mp h0)
    have hPybar : P ≤ Module.annihilator S (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) := by
      intro a ha
      rw [Module.mem_annihilator]
      rintro ⟨z, hz⟩
      apply Subtype.ext
      change a • z = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ rfl
        change Submodule.Quotient.mk (a • y) = (0 : QuotSMulTop x M)
        rw [hyN a ha]
        rfl
      · exact smul_zero a
      · intro u v _ _ hu hv
        rw [smul_add, hu, hv, add_zero]
      · intro r u _ hu
        rw [smul_comm, hu, smul_zero]
    have h_ann_ne_top : Module.annihilator S
        (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) ≠ ⊤ := by
      intro htop
      have h1 : (1 : S) ∈ Module.annihilator S
          (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) := by rw [htop]; trivial
      have := Module.mem_annihilator.mp h1 ⟨ybar, Submodule.subset_span rfl⟩
      exact hybar_ne (by simpa using congrArg Subtype.val this)
    have hxybar : x ∈ Module.annihilator S
        (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) := by
      rw [Module.mem_annihilator]
      intro z
      apply Subtype.ext
      change x • (z : QuotSMulTop x M) = 0
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (z : QuotSMulTop x M)
      rw [← hm]
      change Submodule.Quotient.mk (x • m) = (0 : QuotSMulTop x M)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨m, Submodule.mem_top, rfl⟩
    have hne_sub : (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) ≠ ⊥ := by
      intro hbot
      have hmem : ybar ∈ (⊥ : Submodule S (QuotSMulTop x M)) :=
        hbot ▸ Submodule.subset_span rfl
      exact hybar_ne hmem
    have hnt_sub : Nontrivial (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) := by
      refine ⟨⟨⟨ybar, Submodule.subset_span rfl⟩, 0, fun h => hybar_ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨Q, hQ_ass_sub⟩ :=
      associatedPrimes.nonempty S (Submodule.span S ({ybar} : Set (QuotSMulTop x M)))
    have hQ_ass : Q ∈ associatedPrimes S (QuotSMulTop x M) :=
      hQ_ass_sub.map_of_injective (Submodule.subtype _) Subtype.val_injective
    have hQ_ge_ann : Module.annihilator S
        (Submodule.span S ({ybar} : Set (QuotSMulTop x M))) ≤ Q := by
      obtain ⟨_, z, hz⟩ := isAssociatedPrime_iff.mp hQ_ass_sub
      rw [hz]
      intro a ha
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact Module.mem_annihilator.mp ha z
    have hP_le_Q : P ≤ Q := hPybar.trans hQ_ge_ann
    have hx_in_Q : x ∈ Q := hQ_ge_ann hxybar
    have hx_not_P : x ∉ P := by
      intro hxP
      obtain ⟨_, w, hw⟩ := isAssociatedPrime_iff.mp hP
      have hxw : x • w = 0 := by
        rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot] at hxP
        exact hxP
      have hw0 : w = 0 := hx_reg (by dsimp only; rw [hxw, smul_zero])
      rw [hw0] at hw
      have htop : P = ⊤ := by
        rw [hw, eq_top_iff]
        intro a _
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
        exact smul_zero a
      exact hP_prime.ne_top htop
    have hPQ : P < Q := lt_of_le_of_ne hP_le_Q (fun heq => hx_not_P (heq ▸ hx_in_Q))
    have : Q.IsPrime := hQ_ass.isPrime
    have hih := ih hreg' Q hQ_ass
    have hstep := ringKrullDim_quotient_succ_le_of_lt hPQ
    have hlen : ((x :: rs').length : WithBot ℕ∞) = (rs'.length : WithBot ℕ∞) + 1 := by
      simp [Nat.cast_add]
    rw [hlen]
    calc (rs'.length : WithBot ℕ∞) + 1 ≤ ringKrullDim (S ⧸ Q) + 1 := by gcongr
      _ ≤ ringKrullDim (S ⧸ P) := hstep

/-- Kaplansky's 4-line swap lemma. -/
lemma kaplansky_swap {S : Type*} [CommRing S] [IsNoetherianRing S]
    {N : Type*} [AddCommGroup N] [Module S N] [Module.Finite S N]
    {I : Ideal S} {x z : S} (_hxI : x ∈ I) (hzI : z ∈ I)
    (hx : IsSMulRegular N x) (hz : IsSMulRegular N z)
    (hmax : ∀ a ∈ I, ¬ IsSMulRegular (QuotSMulTop x N) a) :
    ∀ a ∈ I, ¬ IsSMulRegular (QuotSMulTop z N) a := by
  have hsub : (I : Set S) ⊆ ⋃ Q ∈ associatedPrimes S (QuotSMulTop x N), (Q : Set S) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro a ha
    have hnot := hmax a ha
    by_contra h
    apply hnot
    intro u v huv
    have h0 : a • (u - v) = 0 := by rw [smul_sub, sub_eq_zero]; exact huv
    have hsub0 : u - v = 0 := by
      by_contra hne
      exact h ⟨u - v, hne, h0⟩
    exact sub_eq_zero.mp hsub0
  have hfin : (associatedPrimes S (QuotSMulTop x N)).Finite :=
    associatedPrimes.finite S (QuotSMulTop x N)
  let s : Finset (Ideal S) := hfin.toFinset
  have hsub' : (I : Set S) ⊆ ⋃ Q ∈ s, (Q : Set S) := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Set.mem_iUnion₂.mp (hsub ha)
    exact Set.mem_iUnion₂.mpr ⟨Q, hfin.mem_toFinset.mpr hQ, haQ⟩
  obtain ⟨Q, hQs, hIQ⟩ := (Ideal.subset_union_prime (s := s) (f := id) 0 0
    (fun Q hQ _ _ => (hfin.mem_toFinset.mp hQ).isPrime)).mp hsub'
  have hQ_ass := hfin.mem_toFinset.mp hQs
  obtain ⟨_, ybar, hybar⟩ := isAssociatedPrime_iff.mp hQ_ass
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
  have hy_not_x : y ∉ x • (⊤ : Submodule S N) := by
    intro hyx
    have hy0 : (Submodule.Quotient.mk y : QuotSMulTop x N) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hyx
    rw [hy0] at hybar
    have htop : Q = ⊤ := by
      rw [hybar, eq_top_iff]
      intro a _
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact smul_zero a
    exact hQ_ass.isPrime.ne_top htop
  have hzy : z • y ∈ x • (⊤ : Submodule S N) := by
    have hzQ : z ∈ Q := hIQ hzI
    rw [hybar, Submodule.mem_colon_singleton, Submodule.mem_bot] at hzQ
    exact (Submodule.Quotient.mk_eq_zero _).mp hzQ
  rw [Submodule.mem_smul_pointwise_iff_exists] at hzy
  obtain ⟨w, _, hxw⟩ := hzy
  have hw_not_z : w ∉ z • (⊤ : Submodule S N) := by
    intro hwz
    rw [Submodule.mem_smul_pointwise_iff_exists] at hwz
    obtain ⟨u, _, hzu⟩ := hwz
    have heq : z • y = z • (x • u) := by rw [← hxw, ← hzu, smul_comm]
    have hyu : y = x • u := hz heq
    exact hy_not_x (by
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨u, Submodule.mem_top, hyu.symm⟩)
  intro a ha ha_reg
  have hay : a • y ∈ x • (⊤ : Submodule S N) := by
    have haQ : a ∈ Q := hIQ ha
    rw [hybar, Submodule.mem_colon_singleton, Submodule.mem_bot] at haQ
    exact (Submodule.Quotient.mk_eq_zero _).mp haQ
  rw [Submodule.mem_smul_pointwise_iff_exists] at hay
  obtain ⟨v, _, hxv⟩ := hay
  have hzxv : x • (a • w) = x • (z • v) := by
    calc x • (a • w) = a • (x • w) := smul_comm x a w
      _ = a • (z • y) := by rw [hxw]
      _ = z • (a • y) := smul_comm a z y
      _ = z • (x • v) := by rw [← hxv]
      _ = x • (z • v) := smul_comm z x v
  have haw : a • w = z • v := hx hzxv
  have haw0 : a • (Submodule.Quotient.mk w : QuotSMulTop z N) = 0 := by
    change Submodule.Quotient.mk (a • w) = (0 : QuotSMulTop z N)
    rw [Submodule.Quotient.mk_eq_zero, haw, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨v, Submodule.mem_top, rfl⟩
  have hw0 : (Submodule.Quotient.mk w : QuotSMulTop z N) = 0 :=
    ha_reg (by dsimp only; rw [haw0, smul_zero])
  exact hw_not_z ((Submodule.Quotient.mk_eq_zero _).mp hw0)

/-- Equivalence between `QuotSMulTop z M ⧸ ofList rs • ⊤` and `M ⧸ ofList (z :: rs) • ⊤`. -/
noncomputable def quotSMulTopOfListEquiv {S : Type*} [CommRing S]
    (M : Type*) [AddCommGroup M] [Module S M] (z : S) (rs : List S) :
    (QuotSMulTop z M ⧸ (Ideal.ofList rs • (⊤ : Submodule S (QuotSMulTop z M)))) ≃ₗ[S]
      (M ⧸ (Ideal.ofList (z :: rs) • (⊤ : Submodule S M))) := by
  let q1 := Submodule.mkQ (z • (⊤ : Submodule S M))
  let N1 : Submodule S M := Ideal.ofList (z :: rs) • (⊤ : Submodule S M)
  have hle : z • (⊤ : Submodule S M) ≤ N1 := by
    intro m hm
    rw [Submodule.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨u, _, rfl⟩ := hm
    exact Submodule.smul_mem_smul (Ideal.subset_span List.mem_cons_self) Submodule.mem_top
  have hmap : N1.map q1 = Ideal.ofList rs • (⊤ : Submodule S (QuotSMulTop z M)) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      change Ideal.ofList (z :: rs) • (⊤ : Submodule S M) ≤ _
      rw [Ideal.ofList_cons, Submodule.sup_smul]
      refine sup_le ?_ ?_
      · rw [Submodule.ideal_span_singleton_smul]
        intro m hm
        rw [Submodule.mem_comap]
        have h0 : q1 m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
        rw [h0]
        exact Submodule.zero_mem _
      · rw [Submodule.smul_le]
        intro r hr m _
        rw [Submodule.mem_comap, map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [Submodule.smul_le]
      intro r hr v _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      refine ⟨r • m, ?_, map_smul q1 r m⟩
      exact Submodule.smul_mem_smul
        (Ideal.ofList_cons z rs ▸ Ideal.mem_sup_right hr) Submodule.mem_top
  exact (Submodule.quotEquivOfEq _ _ hmap.symm).trans
    (Submodule.quotientQuotientEquivQuotient (z • (⊤ : Submodule S M)) N1 hle)

/-- Concatenating a single regular element on `M ⧸ ofList rs • ⊤` preserves `IsRegular`. -/
lemma isRegular_concat {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    {M : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (rs : List S) (hreg : IsRegular M rs)
    {a : S} (ha : a ∈ maximalIdeal S)
    (ha_reg : IsSMulRegular (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M)) a) :
    IsRegular M (rs ++ [a]) := by
  induction rs generalizing M with
  | nil =>
    simp only [List.nil_append]
    have h0 : Ideal.ofList ([] : List S) • (⊤ : Submodule S M) = ⊥ := by
      simp [Ideal.ofList]
    let e0 : M ≃ₗ[S] (M ⧸ Ideal.ofList ([] : List S) • (⊤ : Submodule S M)) :=
      (Submodule.quotEquivOfEqBot _ h0).symm
    have ha_M : IsSMulRegular M a := by
      intro u v huv
      apply e0.injective
      apply ha_reg
      dsimp only at huv ⊢
      rw [← map_smul, ← map_smul, huv]
    have hnt : Nontrivial (QuotSMulTop a M) := by
      rw [QuotSMulTop, Submodule.Quotient.nontrivial_iff]
      intro htop
      have hM_le : (⊤ : Submodule S M) ≤ maximalIdeal S • (⊤ : Submodule S M) := by
        intro m _
        have hm : m ∈ a • (⊤ : Submodule S M) := by rw [htop]; exact Submodule.mem_top
        rw [Submodule.mem_smul_pointwise_iff_exists] at hm
        obtain ⟨u, _, rfl⟩ := hm
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      have hM_bot : (⊤ : Submodule S M) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) ⊤
          (IsNoetherian.noetherian ⊤) hM_le
          (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
      apply hreg.2
      rw [Ideal.ofList_nil, Submodule.bot_smul]
      exact hM_bot
    exact (isRegular_cons_iff M a []).mpr ⟨ha_M, IsRegular.nil S (QuotSMulTop a M)⟩
  | cons x rs' ih =>
    obtain ⟨hx_reg, hreg'⟩ := (isRegular_cons_iff M x rs').mp hreg
    simp only [List.cons_append]
    rw [isRegular_cons_iff]
    refine ⟨hx_reg, ih hreg' ?_⟩
    let e := quotSMulTopOfListEquiv M x rs'
    intro u v huv
    apply e.injective
    apply ha_reg
    dsimp only at huv ⊢
    rw [← map_smul, ← map_smul, huv]

/-- Kaplansky's theorem: over a Noetherian local ring `S`, if `rs` is a maximal `M`-regular
sequence in `maximalIdeal S`, then every `M`-regular sequence `ys` has `ys.length ≤ rs.length`. -/
lemma kaplansky_length_le_of_maximal {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M]
      (rs : List S), rs.length = n → IsRegular M rs →
      (∀ a ∈ maximalIdeal S, ¬ IsSMulRegular (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M)) a) →
      ∀ ys : List S, IsRegular M ys → ys.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ rs hlen _ hmax ys hys
    have hrs_nil : rs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hrs_nil
    cases ys with
    | nil => exact le_rfl
    | cons y ys' =>
      exfalso
      obtain ⟨hy_reg, hys'_reg⟩ := (isRegular_cons_iff M y ys').mp hys
      have hy_max : y ∈ maximalIdeal S := by
        by_contra hnot
        have hu : IsUnit y := notMem_maximalIdeal.mp hnot
        have hsub : Subsingleton (QuotSMulTop y M) := by
          rw [QuotSMulTop, Submodule.Quotient.subsingleton_iff, eq_top_iff]
          intro m _
          obtain ⟨u, rfl⟩ := hu
          rw [Submodule.mem_smul_pointwise_iff_exists]
          exact ⟨(↑u⁻¹ : S) • m, Submodule.mem_top, by rw [← mul_smul, Units.mul_inv, one_smul]⟩
        apply hys'_reg.2
        exact Subsingleton.elim _ _
      have h0 : Ideal.ofList ([] : List S) • (⊤ : Submodule S M) = ⊥ := by simp [Ideal.ofList]
      let e0 : M ≃ₗ[S] (M ⧸ Ideal.ofList ([] : List S) • (⊤ : Submodule S M)) :=
        (Submodule.quotEquivOfEqBot _ h0).symm
      apply hmax y hy_max
      intro u v huv
      apply e0.symm.injective
      apply hy_reg
      dsimp only at huv ⊢
      rw [← map_smul, ← map_smul, huv]
  | succ k ih =>
    intro M _ _ _ rs hlen hrs_reg hrs_max ys hys_reg
    have hmem_max : ∀ {L : List S}, IsRegular M L → ∀ x ∈ L, x ∈ maximalIdeal S := by
      intro L hL x hx
      by_contra hnot
      have hu : IsUnit x := notMem_maximalIdeal.mp hnot
      apply hL.2
      rw [eq_comm, eq_top_iff]
      intro m _
      obtain ⟨u, rfl⟩ := hu
      have h1 : (1 : S) ∈ Ideal.ofList L := by
        rw [Ideal.eq_top_of_isUnit_mem (Ideal.ofList L) (Ideal.subset_span hx) u.isUnit]
        exact Submodule.mem_top
      simpa using Submodule.smul_mem_smul h1 (Submodule.mem_top (x := m))
    by_contra hgt
    push Not at hgt
    cases rs with
    | nil => simp at hlen
    | cons x rs₀ =>
      have hrs₀_len : rs₀.length = k := by simpa using hlen
      have hys_take : (ys.take (k + 1)).length = k + 1 :=
        List.length_take_of_le (by omega)
      have hreg_prefix : ∀ {L₁ L₂ : List S}, IsRegular M (L₁ ++ L₂) → IsRegular M L₁ := by
        intro L₁ L₂ hL
        refine ⟨((isWeaklyRegular_append_iff M L₁ L₂).mp hL.1).1, fun htop => hL.2 ?_⟩
        rw [eq_comm, eq_top_iff]
        have hle : Ideal.ofList L₁ ≤ Ideal.ofList (L₁ ++ L₂) := by
          rw [Ideal.ofList_append]; exact le_sup_left
        exact htop.le.trans (Submodule.smul_mono_left hle)
      have hys_take_reg : IsRegular M (ys.take (k + 1)) := by
        have hsp := List.take_append_drop (k + 1) ys
        rw [← hsp] at hys_reg
        exact hreg_prefix hys_reg
      have hys_drop_ne : ys.drop (k + 1) ≠ [] := by
        intro h
        have := congrArg List.length (List.take_append_drop (k + 1) ys)
        rw [h, List.append_nil, hys_take] at this
        omega
      obtain ⟨y_next, ys_rem, hdrop⟩ := List.exists_cons_of_ne_nil hys_drop_ne
      have hys_k2_reg : IsRegular M (ys.take (k + 1) ++ [y_next]) := by
        have h1 : (ys.take (k + 1) ++ [y_next]) ++ ys_rem = ys := by
          rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
        rw [← h1] at hys_reg
        exact hreg_prefix hys_reg
      have hperm_rs : IsRegular M (rs₀ ++ [x]) :=
        IsLocalRing.isRegular_of_perm hrs_reg (List.perm_append_singleton x rs₀).symm
      have hx_reg_N1 : IsSMulRegular (M ⧸ Ideal.ofList rs₀ • (⊤ : Submodule S M)) x := by
        have hw := ((isWeaklyRegular_append_iff M rs₀ [x]).mp hperm_rs.1).2
        exact ((isWeaklyRegular_cons_iff _ x []).mp hw).1
      have hynext_reg_N2 :
          IsSMulRegular (M ⧸ Ideal.ofList (ys.take (k + 1)) • (⊤ : Submodule S M)) y_next := by
        have hw := ((isWeaklyRegular_append_iff M (ys.take (k + 1)) [y_next]).mp hys_k2_reg.1).2
        exact ((isWeaklyRegular_cons_iff _ y_next []).mp hw).1
      have hx_max : x ∈ maximalIdeal S := hmem_max hrs_reg x List.mem_cons_self
      have hynext_max : y_next ∈ maximalIdeal S :=
        hmem_max hys_k2_reg y_next (List.mem_append_right _ List.mem_cons_self)
      -- Pick z ∈ maximalIdeal S avoiding Ass(N₁) ∪ Ass(N₂)
      let N₁ := M ⧸ Ideal.ofList rs₀ • (⊤ : Submodule S M)
      let N₂ := M ⧸ Ideal.ofList (ys.take (k + 1)) • (⊤ : Submodule S M)
      have hfin1 : (associatedPrimes S N₁).Finite := associatedPrimes.finite S N₁
      have hfin2 : (associatedPrimes S N₂).Finite := associatedPrimes.finite S N₂
      let s_ass : Finset (Ideal S) := hfin1.toFinset ∪ hfin2.toFinset
      have hnot_sub : ¬ ((maximalIdeal S : Set S) ⊆ ⋃ Q ∈ s_ass, (Q : Set S)) := by
        intro hsub
        obtain ⟨Q, hQs, hmQ⟩ := (Ideal.subset_union_prime (s := s_ass) (f := id) 0 0
          (fun Q hQ _ _ => by
            rcases Finset.mem_union.mp hQ with h1 | h2
            · exact (hfin1.mem_toFinset.mp h1).isPrime
            · exact (hfin2.mem_toFinset.mp h2).isPrime)).mp hsub
        rcases Finset.mem_union.mp hQs with h1 | h2
        · have hQ1 := hfin1.mem_toFinset.mp h1
          have hxzd : x ∈ ⋃ P ∈ associatedPrimes S N₁, (P : Set S) :=
            Set.mem_iUnion₂.mpr ⟨Q, hQ1, hmQ hx_max⟩
          rw [biUnion_associatedPrimes_eq_zero_divisors] at hxzd
          obtain ⟨u, hu0, hxu⟩ := hxzd
          exact hu0 (hx_reg_N1 (by dsimp only; rw [hxu, smul_zero]))
        · have hQ2 := hfin2.mem_toFinset.mp h2
          have hyzd : y_next ∈ ⋃ P ∈ associatedPrimes S N₂, (P : Set S) :=
            Set.mem_iUnion₂.mpr ⟨Q, hQ2, hmQ hynext_max⟩
          rw [biUnion_associatedPrimes_eq_zero_divisors] at hyzd
          obtain ⟨u, hu0, hyu⟩ := hyzd
          exact hu0 (hynext_reg_N2 (by dsimp only; rw [hyu, smul_zero]))
      obtain ⟨z, hz_max, hz_not⟩ := Set.not_subset.mp hnot_sub
      have hz_reg_N1 : IsSMulRegular N₁ z := by
        intro u v huv
        have h0 : z • (u - v) = 0 := by rw [smul_sub, sub_eq_zero]; exact huv
        by_contra hne
        have hsub0 : u - v ≠ 0 := sub_ne_zero.mpr hne
        have hzd : z ∈ ⋃ Q ∈ associatedPrimes S N₁, (Q : Set S) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨u - v, hsub0, h0⟩
        obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hzd
        exact hz_not
          (Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hQ), hzQ⟩)
      have hz_reg_N2 : IsSMulRegular N₂ z := by
        intro u v huv
        have h0 : z • (u - v) = 0 := by rw [smul_sub, sub_eq_zero]; exact huv
        by_contra hne
        have hsub0 : u - v ≠ 0 := sub_ne_zero.mpr hne
        have hzd : z ∈ ⋃ Q ∈ associatedPrimes S N₂, (Q : Set S) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨u - v, hsub0, h0⟩
        obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hzd
        exact hz_not
          (Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hQ), hzQ⟩)
      -- Both rs₀ ++ [z] and (ys.take (k+1)) ++ [z] are M-regular, hence z :: ... are too!
      have hrs₀_reg : IsRegular M rs₀ := hreg_prefix hperm_rs
      have hcat1 : IsRegular M (rs₀ ++ [z]) := isRegular_concat rs₀ hrs₀_reg hz_max hz_reg_N1
      have hcat2 : IsRegular M (ys.take (k + 1) ++ [z]) :=
        isRegular_concat (ys.take (k + 1)) hys_take_reg hz_max hz_reg_N2
      have hz_rs₀ : IsRegular M (z :: rs₀) :=
        IsLocalRing.isRegular_of_perm hcat1 (List.perm_append_singleton z rs₀)
      have hz_ys : IsRegular M (z :: ys.take (k + 1)) :=
        IsLocalRing.isRegular_of_perm hcat2 (List.perm_append_singleton z (ys.take (k + 1)))
      -- Apply kaplansky_swap on N₁ so rs₀ is maximal on QuotSMulTop z M!
      have hmax_N1_x : ∀ a ∈ maximalIdeal S, ¬ IsSMulRegular (QuotSMulTop x N₁) a := by
        intro a ha ha_reg
        apply hrs_max a ha
        let e2 : QuotSMulTop x N₁ ≃ₗ[S] (M ⧸ Ideal.ofList (x :: rs₀) • (⊤ : Submodule S M)) := by
          let q0 := Submodule.mkQ (Ideal.ofList rs₀ • (⊤ : Submodule S M))
          have hle : Ideal.ofList rs₀ • (⊤ : Submodule S M) ≤
              Ideal.ofList (x :: rs₀) • (⊤ : Submodule S M) := by
            rw [Ideal.ofList_cons, Submodule.sup_smul]; exact le_sup_right
          have hmap : (Ideal.ofList (x :: rs₀) • (⊤ : Submodule S M)).map q0 =
              x • (⊤ : Submodule S N₁) := by
            apply le_antisymm
            · rw [Submodule.map_le_iff_le_comap, Ideal.ofList_cons, Submodule.sup_smul]
              refine sup_le ?_ ?_
              · rw [Submodule.ideal_span_singleton_smul]
                intro m hm
                rw [Submodule.mem_smul_pointwise_iff_exists] at hm
                obtain ⟨u, _, rfl⟩ := hm
                change q0 (x • u) ∈ x • (⊤ : Submodule S N₁)
                rw [map_smul, Submodule.mem_smul_pointwise_iff_exists]
                exact ⟨q0 u, Submodule.mem_top, rfl⟩
              · intro m hm
                rw [Submodule.mem_comap]
                have h0 : q0 m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
                rw [h0]; exact Submodule.zero_mem _
            · intro v hv
              rw [Submodule.mem_smul_pointwise_iff_exists] at hv
              obtain ⟨w, _, rfl⟩ := hv
              obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
              refine ⟨x • m, ?_, map_smul q0 x m⟩
              exact Submodule.smul_mem_smul (Ideal.subset_span List.mem_cons_self)
                Submodule.mem_top
          exact (Submodule.quotEquivOfEq _ _ hmap.symm).trans
            (Submodule.quotientQuotientEquivQuotient _ _ hle)
        intro u v huv
        apply e2.symm.injective
        apply ha_reg
        dsimp only at huv ⊢
        rw [← map_smul, ← map_smul, huv]
      have hmax_N1_z : ∀ a ∈ maximalIdeal S, ¬ IsSMulRegular (QuotSMulTop z N₁) a :=
        kaplansky_swap hx_max hz_max hx_reg_N1 hz_reg_N1 hmax_N1_x
      have hmax_Mz : ∀ a ∈ maximalIdeal S,
          ¬ IsSMulRegular
            (QuotSMulTop z M ⧸ Ideal.ofList rs₀ • (⊤ : Submodule S (QuotSMulTop z M))) a := by
        intro a ha ha_reg
        apply hmax_N1_z a ha
        let e_a := quotSMulTopOfListEquiv M z rs₀
        let e_b : QuotSMulTop z N₁ ≃ₗ[S] (M ⧸ Ideal.ofList (z :: rs₀) • (⊤ : Submodule S M)) := by
          let q0 := Submodule.mkQ (Ideal.ofList rs₀ • (⊤ : Submodule S M))
          have hle : Ideal.ofList rs₀ • (⊤ : Submodule S M) ≤
              Ideal.ofList (z :: rs₀) • (⊤ : Submodule S M) := by
            rw [Ideal.ofList_cons, Submodule.sup_smul]; exact le_sup_right
          have hmap : (Ideal.ofList (z :: rs₀) • (⊤ : Submodule S M)).map q0 =
              z • (⊤ : Submodule S N₁) := by
            apply le_antisymm
            · rw [Submodule.map_le_iff_le_comap, Ideal.ofList_cons, Submodule.sup_smul]
              refine sup_le ?_ ?_
              · rw [Submodule.ideal_span_singleton_smul]
                intro m hm
                rw [Submodule.mem_smul_pointwise_iff_exists] at hm
                obtain ⟨u, _, rfl⟩ := hm
                change q0 (z • u) ∈ z • (⊤ : Submodule S N₁)
                rw [map_smul, Submodule.mem_smul_pointwise_iff_exists]
                exact ⟨q0 u, Submodule.mem_top, rfl⟩
              · intro m hm
                rw [Submodule.mem_comap]
                have h0 : q0 m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
                rw [h0]; exact Submodule.zero_mem _
            · intro v hv
              rw [Submodule.mem_smul_pointwise_iff_exists] at hv
              obtain ⟨w, _, rfl⟩ := hv
              obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
              refine ⟨z • m, ?_, map_smul q0 z m⟩
              exact Submodule.smul_mem_smul (Ideal.subset_span List.mem_cons_self)
                Submodule.mem_top
          exact (Submodule.quotEquivOfEq _ _ hmap.symm).trans
            (Submodule.quotientQuotientEquivQuotient _ _ hle)
        let e := e_b.trans e_a.symm
        intro u v huv
        apply e.injective
        apply ha_reg
        dsimp only at huv ⊢
        rw [← map_smul, ← map_smul, huv]
      have hrs₀_Mz : IsRegular (QuotSMulTop z M) rs₀ := (isRegular_cons_iff M z rs₀).mp hz_rs₀ |>.2
      have hys_Mz : IsRegular (QuotSMulTop z M) (ys.take (k + 1)) :=
        (isRegular_cons_iff M z (ys.take (k + 1))).mp hz_ys |>.2
      have hle_k := ih (M := QuotSMulTop z M) rs₀ hrs₀_len hrs₀_Mz hmax_Mz (ys.take (k + 1)) hys_Mz
      omega

/-- Over a Noetherian local ring of finite dimension `k + 1` having an `S`-regular sequence of
length `k + 1`, any `S`-regular element `x ∈ maximalIdeal S` gives a quotient `S ⧸ span {x}`
having a regular sequence of length `k`. -/
lemma exists_regular_quot_span_singleton {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] {k : ℕ} (hdim : ringKrullDim S = ((k + 1 : ℕ) : WithBot ℕ∞))
    (hex_reg : ∃ rs : List S, IsRegular S rs ∧ rs.length = k + 1)
    {x : S} (hx_max : x ∈ maximalIdeal S) (hx_reg : IsSMulRegular S x) :
    ∃ rs' : List (S ⧸ Ideal.span {x}), IsRegular (S ⧸ Ideal.span {x}) rs' ∧ rs'.length = k := by
  have hbound : ∀ l : List S, IsRegular S l → l.length ≤ k + 1 := by
    intro l hl
    have heq := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l hl
    have hnt : Nontrivial (S ⧸ Ideal.ofList l) :=
      Ideal.Quotient.nontrivial_iff.mpr (fun htop => hl.2 (by rw [htop]; simp))
    have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.ofList l) :=
      ringKrullDim_nonneg_of_nontrivial
    have hle : (l.length : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
      calc (l.length : WithBot ℕ∞) = 0 + (l.length : WithBot ℕ∞) := (zero_add _).symm
        _ ≤ ringKrullDim (S ⧸ Ideal.ofList l) + l.length := by gcongr
        _ = ringKrullDim S := heq
        _ = ((k + 1 : ℕ) : WithBot ℕ∞) := hdim
    exact_mod_cast hle
  have h1 : IsRegular S [x] := by
    have : Nontrivial (QuotSMulTop x S) := by
      rw [QuotSMulTop, Submodule.Quotient.nontrivial_iff]
      intro htop
      have h1_mem : (1 : S) ∈ x • (⊤ : Submodule S S) := by rw [htop]; exact Submodule.mem_top
      rw [Submodule.mem_smul_pointwise_iff_exists] at h1_mem
      obtain ⟨u, _, hxu⟩ := h1_mem
      exact (mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_max))
        (isUnit_iff_exists_inv.mpr ⟨u, hxu⟩)
    exact (isRegular_cons_iff S x []).mpr ⟨hx_reg, IsRegular.nil S (QuotSMulTop x S)⟩
  have hmax_ex : ∀ m : ℕ, ∀ l : List S, IsRegular S (x :: l) → (x :: l).length + m = k + 1 →
      ∃ l' : List S, IsRegular S (x :: l') ∧
        ∀ a ∈ maximalIdeal S,
          ¬ IsSMulRegular (S ⧸ Ideal.ofList (x :: l') • (⊤ : Submodule S S)) a := by
    intro m
    induction m with
    | zero =>
      intro l hl hlen
      refine ⟨l, hl, fun a ha ha_reg => ?_⟩
      have hcat := isRegular_concat (x :: l) hl ha ha_reg
      have hle := hbound ((x :: l) ++ [a]) hcat
      simp only [List.length_append, List.length_cons, List.length_nil] at hle hlen
      omega
    | succ m ih =>
      intro l hl hlen
      by_cases hcan : ∃ a ∈ maximalIdeal S,
          IsSMulRegular (S ⧸ Ideal.ofList (x :: l) • (⊤ : Submodule S S)) a
      · obtain ⟨a, ha, ha_reg⟩ := hcan
        have hcat := isRegular_concat (x :: l) hl ha ha_reg
        exact ih (l ++ [a]) hcat (by
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢; omega)
      · push Not at hcan
        exact ⟨l, hl, hcan⟩
  obtain ⟨l', hl'_reg, hl'_max⟩ := hmax_ex k [] h1 (by simp [add_comm])
  obtain ⟨rs₀, hrs₀_reg, hrs₀_len⟩ := hex_reg
  have hge := kaplansky_length_le_of_maximal (x :: l').length (x :: l') rfl hl'_reg hl'_max
    rs₀ hrs₀_reg
  have hle := hbound (x :: l') hl'_reg
  have hl'_len : l'.length = k := by simp at hge hle; omega
  obtain ⟨_, hl'_quot⟩ := (isRegular_cons_iff S x l').mp hl'_reg
  have hspan_eq : x • (⊤ : Submodule S S) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul]; simp
  let e : QuotSMulTop x S ≃ₗ[S] (S ⧸ Ideal.span {x}) := Submodule.quotEquivOfEq _ _ hspan_eq
  have hl'_mod : IsRegular (S ⧸ Ideal.span {x}) l' := (e.isRegular_congr l').mp hl'_quot
  refine ⟨l'.map (Ideal.Quotient.mk (Ideal.span {x})), ?_, by simp [hl'_len]⟩
  have hrel : List.Forall₂ (fun (r : S) (s : S ⧸ Ideal.span {x}) =>
      ∀ y : S ⧸ Ideal.span {x}, r • y = s • y)
      l' (l'.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ _ => rfl)
  exact ((AddEquiv.refl (S ⧸ Ideal.span {x})).isRegular_congr hrel).mp hl'_mod

/-- Cohen-Macaulay height + coheight inequality. -/
lemma cm_dim_le_height_add_dim_quot :
    ∀ (h : ℕ) {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
      {k : ℕ} (_ : ringKrullDim S = (k : WithBot ℕ∞))
      (_ : ∃ rs : List S, IsRegular S rs ∧ rs.length = k)
      (P : Ideal S) [P.IsPrime] (_ : P.height ≤ (h : ℕ∞)),
      (k : WithBot ℕ∞) ≤ (h : WithBot ℕ∞) + ringKrullDim (S ⧸ P) := by
  intro h
  induction h with
  | zero =>
    intro S _ _ _ k hdim ⟨rs, hrs_reg, hrs_len⟩ P hP hht
    have hht0 : P.height = 0 := le_antisymm hht zero_le
    have hP_min : P ∈ minimalPrimes S := by
      refine ⟨⟨hP, bot_le⟩, fun Q hQ hQP => ?_⟩
      by_contra hlt
      have hstrict : Q < P := lt_of_le_of_ne hQP (fun heq => hlt heq.ge)
      have : Q.IsPrime := hQ.1
      have hge1 : (1 : ℕ∞) ≤ P.height := by
        have := Ideal.height_add_one_le_of_lt_of_isPrime hstrict
        calc (1 : ℕ∞) = 0 + 1 := (zero_add 1).symm
          _ ≤ Q.height + 1 := by gcongr; exact zero_le
          _ ≤ P.height := this
      rw [hht0] at hge1
      exact absurd hge1 (by decide)
    have hann : Module.annihilator S S = ⊥ := by
      rw [eq_bot_iff]; intro a ha; simpa using Module.mem_annihilator.mp ha (1 : S)
    have hP_ass : P ∈ associatedPrimes S S := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes S S
      rw [hann]; exact hP_min
    have := length_le_ringKrullDim_quotient_of_mem_associatedPrimes rs hrs_reg P hP_ass
    simpa [hrs_len] using this
  | succ h ih =>
    intro S _ _ _ k hdim ⟨rs, hrs_reg, hrs_len⟩ P hP hht
    by_cases hle : P.height ≤ (h : ℕ∞)
    · have hih := ih hdim ⟨rs, hrs_reg, hrs_len⟩ P hle
      have hmono : (h : WithBot ℕ∞) ≤ ((h + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.le_succ h
      calc (k : WithBot ℕ∞) ≤ (h : WithBot ℕ∞) + ringKrullDim (S ⧸ P) := hih
        _ ≤ ((h + 1 : ℕ) : WithBot ℕ∞) + ringKrullDim (S ⧸ P) := by gcongr
    · have hpos : (1 : ℕ∞) ≤ P.height := by
        have hlt_h : (h : ℕ∞) < P.height := lt_of_not_ge hle
        have hlt_0 : (0 : ℕ∞) < P.height := lt_of_le_of_lt zero_le hlt_h
        cases hv : P.height with
        | top => exact le_top
        | coe m =>
          rw [hv] at hlt_0
          have hm : 1 ≤ m := by exact_mod_cast hlt_0
          exact_mod_cast hm
      have hk_pos : 1 ≤ k := by
        have hP_le : (P.height : WithBot ℕ∞) ≤ ringKrullDim S :=
          Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top
        rw [hdim] at hP_le
        have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) :=
          (WithBot.coe_le_coe.mpr hpos).trans hP_le
        exact_mod_cast h1
      have hnot_le_ass : ∀ Q ∈ associatedPrimes S S, ¬ (P ≤ Q) := by
        intro Q hQ hPQ
        have hdimQ : (k : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) := by
          simpa [hrs_len] using
            length_le_ringKrullDim_quotient_of_mem_associatedPrimes rs hrs_reg Q hQ
        have hdimP : ringKrullDim (S ⧸ Q) ≤ ringKrullDim (S ⧸ P) :=
          ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hPQ)
        obtain ⟨R₀, hR₀_min, hR₀P⟩ := Ideal.exists_minimalPrimes_le (J := P) bot_le
        have hR₀_lt : R₀ < P := by
          refine lt_of_le_of_ne hR₀P ?_
          intro heq
          have : P.height = 0 := by
            rw [← heq]
            have hprime : R₀.IsPrime := hR₀_min.1.1
            have h0 : Order.height (⟨R₀, hprime⟩ : PrimeSpectrum S) = 0 := by
              rw [Order.height_eq_zero]
              intro q hq
              exact hR₀_min.2 ⟨q.isPrime, bot_le⟩ hq
            rw [← PrimeSpectrum.height_eq_orderHeight ⟨R₀, hprime⟩] at h0
            exact h0
          rw [this] at hpos
          exact absurd hpos (by decide)
        have : R₀.IsPrime := hR₀_min.1.1
        have hlt_dim : ringKrullDim (S ⧸ P) + 1 ≤ (k : WithBot ℕ∞) := by
          calc ringKrullDim (S ⧸ P) + 1 ≤ ringKrullDim (S ⧸ R₀) :=
                ringKrullDim_quotient_succ_le_of_lt hR₀_lt
            _ ≤ ringKrullDim S := ringKrullDim_quotient_le R₀
            _ = (k : WithBot ℕ∞) := hdim
        have hbad : (k : WithBot ℕ∞) + 1 ≤ (k : WithBot ℕ∞) := by
          calc (k : WithBot ℕ∞) + 1 ≤ ringKrullDim (S ⧸ P) + 1 := by
                have := hdimQ.trans hdimP; gcongr
            _ ≤ (k : WithBot ℕ∞) := hlt_dim
        have hbad_nat : k + 1 ≤ k := by exact_mod_cast hbad
        omega
      have hfin : (associatedPrimes S S).Finite := associatedPrimes.finite S S
      let s : Finset (Ideal S) := hfin.toFinset
      have hnot_sub : ¬ ((P : Set S) ⊆ ⋃ Q ∈ s, (Q : Set S)) := by
        intro hsub
        obtain ⟨Q, hQs, hPQ⟩ := (Ideal.subset_union_prime (s := s) (f := id) 0 0
          (fun Q hQ _ _ => (hfin.mem_toFinset.mp hQ).isPrime)).mp hsub
        exact hnot_le_ass Q (hfin.mem_toFinset.mp hQs) hPQ
      obtain ⟨x, hxP, hx_not⟩ := Set.not_subset.mp hnot_sub
      have hx_nzd : x ∈ nonZeroDivisors S := by
        by_contra hnot
        have hmem : x ∈ ⋃ Q ∈ associatedPrimes S S, (Q : Set S) := by
          rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
          exact hnot
        obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hmem
        exact hx_not (Set.mem_iUnion₂.mpr ⟨Q, hfin.mem_toFinset.mpr hQ, hxQ⟩)
      have hx_max : x ∈ maximalIdeal S := le_maximalIdeal hP.ne_top hxP
      have hx_reg : IsSMulRegular S x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx_nzd
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hnt : Nontrivial (S ⧸ Ideal.span {x}) :=
        Ideal.Quotient.nontrivial_iff.mpr (by
          rw [ne_eq, Ideal.span_singleton_eq_top]
          exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_max))
      have : IsLocalRing (S ⧸ Ideal.span {x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
      have hdim_q : ringKrullDim (S ⧸ Ideal.span {x}) = (k' : WithBot ℕ∞) := by
        have hadd :=
          ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
            hx_nzd hx_max
        rw [hdim] at hadd
        cases hq : ringKrullDim (S ⧸ Ideal.span {x}) with
        | bot =>
          have hnn := ringKrullDim_nonneg_of_nontrivial (R := S ⧸ Ideal.span {x})
          rw [hq] at hnn
          exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
        | coe v =>
          rw [hq] at hadd
          have hv : v + 1 = (k' : ℕ∞) + 1 := by exact_mod_cast hadd
          cases v with
          | top =>
            simp only [top_add] at hv
            have hne : (⊤ : ℕ∞) ≠ ((k' + 1 : ℕ) : ℕ∞) := ENat.top_ne_natCast (k' + 1)
            exact absurd hv (by simpa using hne)
          | coe m =>
            have : m + 1 = k' + 1 := by exact_mod_cast hv
            have : m = k' := by omega
            simp [this]
      obtain ⟨rs', hrs'_reg, hrs'_len⟩ :=
        exists_regular_quot_span_singleton hdim ⟨rs, hrs_reg, hrs_len⟩ hx_max hx_reg
      let P' : Ideal (S ⧸ Ideal.span {x}) := P.map (Ideal.Quotient.mk (Ideal.span {x}))
      have hspan_le : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hxP
      have hP'_prime : P'.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hspan_le)
      have hP'_ht : P'.height ≤ (h : ℕ∞) := by
        change (⟨P', hP'_prime⟩ : PrimeSpectrum (S ⧸ Ideal.span {x})).asIdeal.height ≤ (h : ℕ∞)
        rw [PrimeSpectrum.height_eq_orderHeight, Order.height_le_iff]
        intro p hp_last
        let q₀ : LTSeries (PrimeSpectrum S) :=
          p.map (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {x}))) (fun a b hab => by
            refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
            intro heq
            apply hab.ne
            apply PrimeSpectrum.ext
            exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
              (congrArg PrimeSpectrum.asIdeal heq))
        obtain ⟨R₀, hR₀_min, hR₀_le⟩ :=
          Ideal.exists_minimalPrimes_le (J := (q₀.head).asIdeal) bot_le
        have hR₀_lt : (⟨R₀, hR₀_min.1.1⟩ : PrimeSpectrum S) < q₀.head := by
          refine lt_of_le_of_ne hR₀_le ?_
          intro heq
          have hx_in_head : x ∈ (q₀.head).asIdeal := by
            change Ideal.Quotient.mk (Ideal.span {x}) x ∈ (p.head).asIdeal
            have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
            rw [h0]
            exact (p.head).asIdeal.zero_mem
          have hR₀_eq : R₀ = (q₀.head).asIdeal := congrArg PrimeSpectrum.asIdeal heq
          have hx_in_R₀ : x ∈ R₀ := hR₀_eq.symm ▸ hx_in_head
          have hann : Module.annihilator S S = ⊥ := by
            rw [eq_bot_iff]; intro a ha; simpa using Module.mem_annihilator.mp ha (1 : S)
          have hR₀_ass : R₀ ∈ associatedPrimes S S := by
            apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes S S
            rw [hann]; exact hR₀_min
          have hx_zd : x ∈ (nonZeroDivisors S : Set S)ᶜ := by
            rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
            exact Set.mem_iUnion₂.mpr ⟨R₀, hR₀_ass, hx_in_R₀⟩
          exact hx_zd hx_nzd
        let q := q₀.cons ⟨R₀, hR₀_min.1.1⟩ hR₀_lt
        have hq_last : q.last ≤ ⟨P, hP⟩ := by
          have hlast_cons : q.last = q₀.last := RelSeries.last_cons _ _ _
          rw [hlast_cons]
          change (p.last).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {x})) ≤ P
          have hcm := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
            Ideal.Quotient.mk_surjective P
          change P'.comap (Ideal.Quotient.mk (Ideal.span {x})) = _ at hcm
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hspan_le] at hcm
          rw [← hcm]
          exact Ideal.comap_mono hp_last
        have hq_len : (q.length : ℕ∞) ≤ P.height := by
          change (q.length : ℕ∞) ≤ (⟨P, hP⟩ : PrimeSpectrum S).asIdeal.height
          rw [PrimeSpectrum.height_eq_orderHeight]
          exact Order.length_le_height hq_last
        have hq_eq : q.length = p.length + 1 := by simp [q, q₀]; rfl
        rw [hq_eq] at hq_len
        have hle_succ : (p.length : ℕ∞) + 1 ≤ (h : ℕ∞) + 1 := by
          simpa using hq_len.trans hht
        have : p.length + 1 ≤ h + 1 := by exact_mod_cast hle_succ
        exact_mod_cast (show p.length ≤ h by omega)
      have hih := ih hdim_q ⟨rs', hrs'_reg, hrs'_len⟩ P' hP'_ht
      have hquot_eq : ringKrullDim ((S ⧸ Ideal.span {x}) ⧸ P') = ringKrullDim (S ⧸ P) :=
        ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hspan_le)
      rw [hquot_eq] at hih
      have hstep : ((k' + 1 : ℕ) : WithBot ℕ∞) = (k' : WithBot ℕ∞) + 1 := by simp
      have hstep2 : ((h + 1 : ℕ) : WithBot ℕ∞) + ringKrullDim (S ⧸ P) =
          ((h : WithBot ℕ∞) + ringKrullDim (S ⧸ P)) + 1 := by
        simp [add_assoc, add_comm]
      rw [hstep, hstep2]
      gcongr

/-- Serre's `S₁` for Cohen-Macaulay local rings: every associated prime is minimal. -/
lemma cm_associatedPrimes_minimal {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    {k : ℕ} (hdim : ringKrullDim S = (k : WithBot ℕ∞))
    (hex : ∃ rs : List S, IsRegular S rs ∧ rs.length = k)
    {P : Ideal S} (hP : P ∈ associatedPrimes S S) : P ∈ minimalPrimes S := by
  obtain ⟨rs, hrs_reg, hrs_len⟩ := hex
  have hP_prime : P.IsPrime := hP.isPrime
  have hdimP : (k : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
    simpa [hrs_len] using length_le_ringKrullDim_quotient_of_mem_associatedPrimes rs hrs_reg P hP
  refine ⟨⟨hP_prime, bot_le⟩, fun Q hQ hQP => ?_⟩
  by_contra hnot
  have hlt : Q < P := lt_of_le_of_ne hQP (fun heq => hnot heq.ge)
  have hstep := ringKrullDim_quotient_succ_le_of_lt (hP := hQ.1) (hQ := hP_prime) hlt
  have hbad : (k : WithBot ℕ∞) + 1 ≤ (k : WithBot ℕ∞) := by
    calc (k : WithBot ℕ∞) + 1 ≤ ringKrullDim (S ⧸ P) + 1 := by gcongr
      _ ≤ ringKrullDim (S ⧸ Q) := hstep
      _ ≤ ringKrullDim S := ringKrullDim_quotient_le Q
      _ = (k : WithBot ℕ∞) := hdim
  have hnat : k + 1 ≤ k := by exact_mod_cast hbad
  omega

/-- Serre's `R₀ + S₁ ⇒ IsReduced` for a Noetherian ring `B`. -/
lemma isReduced_of_associatedPrimes_minimal_and_loc_reduced {B : Type*} [CommRing B]
    [IsNoetherianRing B]
    (hS1 : ∀ P ∈ associatedPrimes B B, P ∈ minimalPrimes B)
    (hR0 : ∀ (P : Ideal B) [P.IsPrime], P ∈ minimalPrimes B → IsReduced (Localization.AtPrime P)) :
    IsReduced B := by
  refine ⟨fun b ⟨m, hm⟩ => ?_⟩
  by_contra hb0
  obtain ⟨P, hP_ass, hcolon_le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B b hb0
  have hP_min : P ∈ minimalPrimes B := hS1 P hP_ass
  have : P.IsPrime := hP_ass.isPrime
  have : IsReduced (Localization.AtPrime P) := hR0 P hP_min
  have hnil : IsNilpotent (algebraMap B (Localization.AtPrime P) b) :=
    ⟨m, by rw [← map_pow, hm, map_zero]⟩
  have hzero : algebraMap B (Localization.AtPrime P) b = 0 := IsReduced.eq_zero _ hnil
  obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp hzero
  have hs_col : s ∈ (⊥ : Submodule B B).colon {b} := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact hsb
  exact hs (hcolon_le hs_col)


section Section3And5

/-- Transporting `IsRegular` along a ring equivalence. -/
lemma isRegular_map_ringEquiv {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T)
    (rs : List R) (hrs : IsRegular R rs) : IsRegular T (rs.map e) := by
  have hrel : List.Forall₂ (fun (r : R) (t : T) => ∀ x : R, e (r • x) = t • e x)
      rs (rs.map e) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => map_mul e r x)
  exact (e.toAddEquiv.isRegular_congr hrel).mp hrs

/-- Matsumura Theorem 17.4(iii): modding out a Cohen-Macaulay local ring of dim `k` by `r ≤ k`
elements in `maximalIdeal S` whose quotient has dim `k - r` yields a CM ring of dim `k - r`. -/
lemma cm_quot_of_ofList_dim_eq :
    ∀ (r : ℕ) {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
      {k : ℕ} (_ : r ≤ k) (_ : ringKrullDim S = (k : WithBot ℕ∞))
      (_ : ∃ rs : List S, IsRegular S rs ∧ rs.length = k)
      (l : List S) (_ : l.length = r) (_ : ∀ a ∈ l, a ∈ maximalIdeal S)
      (_ : ringKrullDim (S ⧸ Ideal.ofList l) = ((k - r : ℕ) : WithBot ℕ∞)),
      ∃ rs' : List (S ⧸ Ideal.ofList l),
        IsRegular (S ⧸ Ideal.ofList l) rs' ∧ rs'.length = k - r := by
  intro r
  induction r with
  | zero =>
    intro S _ _ _ k _ _ ⟨rs, hrs_reg, hrs_len⟩ l hlen _ _
    cases l with
    | cons _ _ => simp at hlen
    | nil =>
      have hbot : Ideal.ofList ([] : List S) = ⊥ := Ideal.ofList_nil
      let e : S ≃+* (S ⧸ Ideal.ofList ([] : List S)) :=
        (RingEquiv.quotientBot S).symm.trans (Ideal.quotEquivOfEq hbot.symm)
      refine ⟨rs.map e, isRegular_map_ringEquiv e rs hrs_reg, ?_⟩
      simp [hrs_len]
  | succ r ih =>
    intro S _ _ _ k hrk hdim hex l hlen hmem hdim_q
    cases l with
    | nil => simp at hlen
    | cons x l' =>
      have hx_max : x ∈ maximalIdeal S := hmem x List.mem_cons_self
      have hl'_len : l'.length = r := Nat.succ.inj hlen
      have hnt : Nontrivial (S ⧸ Ideal.span {x}) :=
        Ideal.Quotient.nontrivial_iff.mpr (by
          rw [ne_eq, Ideal.span_singleton_eq_top]
          exact mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_max))
      have : IsLocalRing (S ⧸ Ideal.span {x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective
      let l'' : List (S ⧸ Ideal.span {x}) := l'.map (Ideal.Quotient.mk (Ideal.span {x}))
      have hmem'' : ∀ y ∈ l'', y ∈ maximalIdeal (S ⧸ Ideal.span {x}) := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        have ha_max := hmem a (List.mem_cons_of_mem _ ha)
        change Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (S ⧸ Ideal.span {x})
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨u, hu_eq⟩ := hu
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : S ⧸ Ideal.span {x})
        have h1 : a * b - 1 ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self])
        have h1_mem : (1 : S) ∈ maximalIdeal S := by
          have hsub := (maximalIdeal S).sub_mem ((maximalIdeal S).mul_mem_right b ha_max)
            (((Ideal.span_singleton_le_iff_mem _).mpr hx_max) h1)
          simp at hsub
        exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
      have hle_span : Ideal.span {x} ≤ Ideal.ofList (x :: l') := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span List.mem_cons_self
      have hmap_eq : (Ideal.ofList (x :: l')).map (Ideal.Quotient.mk (Ideal.span {x})) =
          Ideal.ofList l'' := by
        rw [Ideal.map_ofList]
        simp only [List.map_cons, Ideal.ofList_cons, l'']
        have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
      let eQuot : ((S ⧸ Ideal.span {x}) ⧸ Ideal.ofList l'') ≃+* (S ⧸ Ideal.ofList (x :: l')) :=
        (Ideal.quotEquivOfEq hmap_eq.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hle_span)
      have hdim_qq : ringKrullDim ((S ⧸ Ideal.span {x}) ⧸ Ideal.ofList l'') =
          ((k - (r + 1) : ℕ) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_of_ringEquiv eQuot, hdim_q]
      -- Show x is a non-zero-divisor by avoiding associatedPrimes S S
      have hx_nzd : x ∈ nonZeroDivisors S := by
        by_contra hnot
        have hmem_ass : x ∈ ⋃ P ∈ associatedPrimes S S, (P : Set S) := by
          rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
          exact hnot
        obtain ⟨P, hP_ass, hxP⟩ := Set.mem_iUnion₂.mp hmem_ass
        obtain ⟨rs, hrs_reg, hrs_len⟩ := hex
        have hdimP : (k : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
          simpa [hrs_len] using
            length_le_ringKrullDim_quotient_of_mem_associatedPrimes rs hrs_reg P hP_ass
        have hspanP : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hxP
        have hdim_x : (k : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span {x}) :=
          hdimP.trans (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hspanP))
        have hstep := ringKrullDim_le_ringKrullDim_quot_ofList_add_length l'' hmem''
        rw [hdim_qq] at hstep
        have hlen'' : l''.length = r := by simp [l'', hl'_len]
        rw [hlen''] at hstep
        have hbad : (k : WithBot ℕ∞) ≤ (((k - (r + 1)) + r : ℕ) : WithBot ℕ∞) := by
          have := hdim_x.trans hstep
          simpa [Nat.cast_add] using this
        have hnat : k ≤ (k - (r + 1)) + r := by exact_mod_cast hbad
        omega
      have hx_reg : IsSMulRegular S x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx_nzd
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hdim_x : ringKrullDim (S ⧸ Ideal.span {x}) = (k' : WithBot ℕ∞) := by
        have hadd :=
          ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
            hx_nzd hx_max
        rw [hdim] at hadd
        cases hq : ringKrullDim (S ⧸ Ideal.span {x}) with
        | bot =>
          have hnn := ringKrullDim_nonneg_of_nontrivial (R := S ⧸ Ideal.span {x})
          rw [hq] at hnn
          exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
        | coe v =>
          rw [hq] at hadd
          have hv : v + 1 = (k' : ℕ∞) + 1 := by exact_mod_cast hadd
          cases v with
          | top =>
            simp only [top_add] at hv
            exact absurd hv (by simpa using ENat.top_ne_natCast (k' + 1))
          | coe m =>
            have : m + 1 = k' + 1 := by exact_mod_cast hv
            have : m = k' := by omega
            simp [this]
      obtain ⟨rs₁, hrs₁_reg, hrs₁_len⟩ := exists_regular_quot_span_singleton hdim hex hx_max hx_reg
      have hdim_qq' : ringKrullDim ((S ⧸ Ideal.span {x}) ⧸ Ideal.ofList l'') =
          ((k' - r : ℕ) : WithBot ℕ∞) := by
        rw [hdim_qq]
        have : k' + 1 - (r + 1) = k' - r := by omega
        rw [this]
      obtain ⟨rs₂, hrs₂_reg, hrs₂_len⟩ :=
        ih (show r ≤ k' by omega) hdim_x ⟨rs₁, hrs₁_reg, hrs₁_len⟩ l''
          (by simp [l'', hl'_len]) hmem'' hdim_qq'
      refine ⟨rs₂.map eQuot, isRegular_map_ringEquiv eQuot rs₂ hrs₂_reg, ?_⟩
      simp [hrs₂_len]

/-- Commutation of localization at a prime and quotient by an ideal `I ≤ M`. -/
noncomputable def quotientLocalizationAtPrimeEquiv {A : Type*} [CommRing A]
    (I : Ideal A) (M : Ideal A) [M.IsPrime] (M' : Ideal (A ⧸ I)) [M'.IsPrime]
    (hcom : M'.comap (Ideal.Quotient.mk I) = M) :
    (Localization.AtPrime M ⧸ I.map (algebraMap A (Localization.AtPrime M))) ≃+*
      Localization.AtPrime M' := by
  let f₀ : A →+* Localization.AtPrime M' :=
    (algebraMap (A ⧸ I) (Localization.AtPrime M')).comp (Ideal.Quotient.mk I)
  have hf₀_units : ∀ s : M.primeCompl, IsUnit (f₀ s.1) := by
    intro s
    have hs' : Ideal.Quotient.mk I s.1 ∈ M'.primeCompl := by
      intro hm
      exact s.2 (hcom ▸ hm)
    exact IsLocalization.map_units (Localization.AtPrime M') ⟨Ideal.Quotient.mk I s.1, hs'⟩
  let to_aux : Localization.AtPrime M →+* Localization.AtPrime M' :=
    IsLocalization.lift hf₀_units
  have hker : I.map (algebraMap A (Localization.AtPrime M)) ≤ RingHom.ker to_aux := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change to_aux (algebraMap A (Localization.AtPrime M) a) = 0
    rw [IsLocalization.lift_eq]
    change algebraMap (A ⧸ I) (Localization.AtPrime M') (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let toFun : (Localization.AtPrime M ⧸ I.map (algebraMap A (Localization.AtPrime M))) →+*
      Localization.AtPrime M' :=
    Ideal.Quotient.lift _ to_aux (fun _ hx => hker hx)
  let g₀ : A →+* (Localization.AtPrime M ⧸ I.map (algebraMap A (Localization.AtPrime M))) :=
    (Ideal.Quotient.mk _).comp (algebraMap A (Localization.AtPrime M))
  have hg₀_ker : ∀ a ∈ I, g₀ a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let inv_aux : (A ⧸ I) →+*
      (Localization.AtPrime M ⧸ I.map (algebraMap A (Localization.AtPrime M))) :=
    Ideal.Quotient.lift I g₀ hg₀_ker
  have hinv_units : ∀ u : M'.primeCompl, IsUnit (inv_aux u.1) := by
    intro u
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.1
    have haM : a ∈ M.primeCompl := by
      intro hmem
      have : u.1 ∈ M' := by
        rw [← ha]
        change a ∈ M'.comap (Ideal.Quotient.mk I)
        rw [hcom]
        exact hmem
      exact u.2 this
    rw [← ha]
    change IsUnit (Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime M) a))
    exact (IsLocalization.map_units (Localization.AtPrime M) ⟨a, haM⟩).map _
  let invFun : Localization.AtPrime M' →+*
      (Localization.AtPrime M ⧸ I.map (algebraMap A (Localization.AtPrime M))) :=
    IsLocalization.lift hinv_units
  have hleft : invFun.comp toFun = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext M.primeCompl
    ext a
    change invFun (to_aux (algebraMap A (Localization.AtPrime M) a)) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime M) a)
    rw [IsLocalization.lift_eq]
    change invFun (algebraMap (A ⧸ I) (Localization.AtPrime M') (Ideal.Quotient.mk I a)) = _
    rw [IsLocalization.lift_eq]
    rfl
  have hright : toFun.comp invFun = RingHom.id _ := by
    apply IsLocalization.ringHom_ext M'.primeCompl
    apply Ideal.Quotient.ringHom_ext
    ext a
    change toFun (invFun (algebraMap (A ⧸ I) (Localization.AtPrime M') (Ideal.Quotient.mk I a))) =
      algebraMap (A ⧸ I) (Localization.AtPrime M') (Ideal.Quotient.mk I a)
    rw [IsLocalization.lift_eq]
    change to_aux (algebraMap A (Localization.AtPrime M) a) = _
    rw [IsLocalization.lift_eq]
    rfl
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := RingHom.congr_fun hleft
      right_inv := RingHom.congr_fun hright
      map_mul' := toFun.map_mul
      map_add' := toFun.map_add }

/-- Image of a maximal ideal `M ≥ I` in `A ⧸ I` is maximal. -/
lemma map_mk_isMaximal {A : Type*} [CommRing A] {I M : Ideal A} [hM : M.IsMaximal] (hIM : I ≤ M) :
    (M.map (Ideal.Quotient.mk I)).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hf : IsField (A ⧸ M) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mp hM
  let e : ((A ⧸ I) ⧸ M.map (Ideal.Quotient.mk I)) ≃+* (A ⧸ M) :=
    DoubleQuot.quotQuotEquivQuotOfLE hIM
  refine ⟨⟨0, 1, fun h => hf.exists_pair_ne.choose_spec.choose_spec ?_⟩, mul_comm, fun {x} hx => ?_⟩
  · have h01 : (0 : A ⧸ M) = 1 := by simpa using congrArg e h
    have hsub : Subsingleton (A ⧸ M) := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _
  · have hex : e x ≠ 0 := fun h0 => hx (e.injective (by rwa [map_zero]))
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel hex
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_mul, map_one, e.apply_symm_apply, hy]

/-- Height of a prime `P ≤ M` is preserved under localization at `M`. -/
lemma height_map_atPrime {A : Type*} [CommRing A] (P M : Ideal A) [P.IsPrime] [M.IsPrime]
    (hPM : P ≤ M) :
    (P.map (algebraMap A (Localization.AtPrime M))).height = P.height := by
  classical
  have hP_map_prime : (P.map (algebraMap A (Localization.AtPrime M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl _ P inferInstance
      (Set.disjoint_left.mpr fun x hxM hxP => hxM (hPM hxP))
  have hcom_P : (P.map (algebraMap A (Localization.AtPrime M))).comap
      (algebraMap A (Localization.AtPrime M)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint M.primeCompl _ inferInstance
      (Set.disjoint_left.mpr fun x hxM hxP => hxM (hPM hxP))
  change (⟨P.map (algebraMap A (Localization.AtPrime M)), hP_map_prime⟩ :
      PrimeSpectrum (Localization.AtPrime M)).asIdeal.height =
    (⟨P, inferInstance⟩ : PrimeSpectrum A).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  apply le_antisymm
  · rw [Order.height_le_iff]
    intro p hp_last
    let q : LTSeries (PrimeSpectrum A) :=
      p.map (PrimeSpectrum.comap (algebraMap A (Localization.AtPrime M))) (fun a b hab => by
        refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
        intro heq
        apply hab.ne
        apply PrimeSpectrum.ext
        have ha := IsLocalization.map_under M.primeCompl (Localization.AtPrime M) a.asIdeal
        have hb := IsLocalization.map_under M.primeCompl (Localization.AtPrime M) b.asIdeal
        have heq' : Ideal.under A a.asIdeal = Ideal.under A b.asIdeal :=
          congrArg PrimeSpectrum.asIdeal heq
        rw [← ha, ← hb, heq'])
    have hq_last : q.last ≤ ⟨P, inferInstance⟩ := by
      change (p.last).asIdeal.comap (algebraMap A (Localization.AtPrime M)) ≤ P
      rw [← hcom_P]
      exact Ideal.comap_mono hp_last
    have hlen : q.length = p.length := rfl
    rw [← hlen]
    exact Order.length_le_height hq_last
  · rw [Order.height_le_iff]
    intro p hp_last
    let toS : PrimeSpectrum A → PrimeSpectrum (Localization.AtPrime M) := fun r =>
      if hr : r.asIdeal ≤ M then
        ⟨r.asIdeal.map (algebraMap A (Localization.AtPrime M)),
          IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl _ r.asIdeal r.isPrime
            (Set.disjoint_left.mpr fun x hxM hx => hxM (hr hx))⟩
      else ⟨P.map (algebraMap A (Localization.AtPrime M)), hP_map_prime⟩
    have hle_M : ∀ i, (p i).asIdeal ≤ M := fun i =>
      le_trans (p.monotone (Fin.le_last i)) (le_trans hp_last hPM)
    let q : LTSeries (PrimeSpectrum (Localization.AtPrime M)) :=
      { length := p.length
        toFun := fun i => toS (p i)
        step := fun i => by
          have hi : (p i.castSucc).asIdeal ≤ M := hle_M i.castSucc
          have hi' : (p i.succ).asIdeal ≤ M := hle_M i.succ
          dsimp only [toS]
          rw [dif_pos hi, dif_pos hi']
          have hlt : (p i.castSucc).asIdeal < (p i.succ).asIdeal := p.step i
          refine lt_of_le_of_ne (Ideal.map_mono hlt.le) ?_
          intro heq
          apply hlt.ne
          have h1 := IsLocalization.under_map_of_isPrime_disjoint M.primeCompl
            (Localization.AtPrime M) (p i.castSucc).isPrime
            (Set.disjoint_left.mpr fun x hxM hx => hxM (hi hx))
          have h2 := IsLocalization.under_map_of_isPrime_disjoint M.primeCompl
            (Localization.AtPrime M) (p i.succ).isPrime
            (Set.disjoint_left.mpr fun x hxM hx => hxM (hi' hx))
          rw [← h1, ← h2]
          exact congrArg (Ideal.under A) heq }
    have hq_last : q.last ≤ ⟨P.map (algebraMap A (Localization.AtPrime M)), hP_map_prime⟩ := by
      change (toS p.last).asIdeal ≤ P.map (algebraMap A (Localization.AtPrime M))
      have hlast : p.last.asIdeal ≤ M := le_trans hp_last hPM
      dsimp only [toS]
      rw [dif_pos hlast]
      exact Ideal.map_mono hp_last
    exact Order.length_le_height hq_last

/-- Height is preserved under ring equivalences. -/
lemma height_map_ringEquiv {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T)
    (P : Ideal R) [P.IsPrime] :
    (P.map e.toRingHom).height = P.height := by
  have hP' : (P.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  change (⟨P.map e.toRingHom, hP'⟩ : PrimeSpectrum T).asIdeal.height =
    (⟨P, inferInstance⟩ : PrimeSpectrum R).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  apply le_antisymm
  · rw [Order.height_le_iff]
    intro p hp_last
    let q : LTSeries (PrimeSpectrum R) :=
      p.map (PrimeSpectrum.comap e.toRingHom) (fun a b hab => by
        refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
        intro heq
        apply hab.ne
        apply PrimeSpectrum.ext
        exact Ideal.comap_injective_of_surjective _ e.surjective
          (congrArg PrimeSpectrum.asIdeal heq))
    have hq_last : q.last ≤ ⟨P, inferInstance⟩ := by
      change (p.last).asIdeal.comap e.toRingHom ≤ P
      have hcm : (P.map e.toRingHom).comap e.toRingHom = P := by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        exact ⟨fun ⟨y, hy, hyx⟩ => e.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      rw [← hcm]
      exact Ideal.comap_mono hp_last
    exact Order.length_le_height hq_last
  · rw [Order.height_le_iff]
    intro p hp_last
    let q : LTSeries (PrimeSpectrum T) :=
      p.map (PrimeSpectrum.comap e.symm.toRingHom) (fun a b hab => by
        refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
        intro heq
        apply hab.ne
        apply PrimeSpectrum.ext
        exact Ideal.comap_injective_of_surjective _ e.symm.surjective
          (congrArg PrimeSpectrum.asIdeal heq))
    have hq_last : q.last ≤ ⟨P.map e.toRingHom, hP'⟩ := by
      change (p.last).asIdeal.comap e.symm.toRingHom ≤ P.map e.toRingHom
      have hcm : P.comap e.symm.toRingHom = P.map e.toRingHom := by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        exact ⟨fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩,
          fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa using hy⟩
      rw [← hcm]
      exact Ideal.comap_mono hp_last
    exact Order.length_le_height hq_last

/-- For any prime `P` of `R`, `P.height + ringKrullDim (R ⧸ P) ≤ ringKrullDim R`. -/
lemma height_add_dim_quot_le_ringKrullDim {R : Type*} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) ≤ ringKrullDim R := by
  have hntP : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have hntR : Nontrivial R := ⟨⟨0, 1, fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P
    (h ▸ P.zero_mem) isUnit_one)⟩⟩
  have : Nonempty (PrimeSpectrum (R ⧸ P)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hntP
  have : Nonempty (PrimeSpectrum R) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hntR
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  change (⟨P, hP⟩ : PrimeSpectrum R).asIdeal.height + _ ≤ _
  rw [PrimeSpectrum.height_eq_orderHeight, Order.height]
  have hht_eq :
      (⨆ p : LTSeries (PrimeSpectrum R), ⨆ (_ : p.last ≤ ⟨P, hP⟩), (p.length : ℕ∞)) =
      ⨆ p : { p : LTSeries (PrimeSpectrum R) // p.last ≤ ⟨P, hP⟩ }, (p.1.length : ℕ∞) :=
    le_antisymm
      (iSup₂_le fun p hp =>
        le_iSup (fun s : { p : LTSeries (PrimeSpectrum R) // p.last ≤ ⟨P, hP⟩ } =>
          (s.1.length : ℕ∞)) ⟨p, hp⟩)
      (iSup_le fun ⟨p, hp⟩ =>
        le_iSup₂ (f := fun (p : LTSeries (PrimeSpectrum R)) (_ : p.last ≤ ⟨P, hP⟩) =>
          (p.length : ℕ∞)) p hp)
  rw [hht_eq]
  have : Nonempty { p : LTSeries (PrimeSpectrum R) // p.last ≤ ⟨P, hP⟩ } :=
    ⟨⟨RelSeries.singleton _ ⟨P, hP⟩, le_rfl⟩⟩
  rw [ENat.iSup_add]
  refine iSup_le fun ⟨p, hp_last⟩ => ?_
  rw [ENat.add_iSup]
  refine iSup_le fun q => ?_
  let q₀ : LTSeries (PrimeSpectrum R) :=
    q.map (PrimeSpectrum.comap (Ideal.Quotient.mk P)) (fun a b hab => by
      refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
      intro heq
      apply hab.ne
      apply PrimeSpectrum.ext
      exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        (congrArg PrimeSpectrum.asIdeal heq))
  have hP_le_head : (⟨P, hP⟩ : PrimeSpectrum R) ≤ q₀.head := by
    intro a ha
    change Ideal.Quotient.mk P a ∈ (q.head).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact (q.head).asIdeal.zero_mem
  have hle_connect : p.last ≤ q₀.head := hp_last.trans hP_le_head
  by_cases heq : p.last = q₀.head
  · let r := p.smash q₀ heq
    have hr_len : r.length = p.length + q.length := by simp [r, q₀]; rfl
    rw [← Nat.cast_add, ← hr_len]
    exact le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : ℕ∞)) r
  · have hlt : p.last < q₀.head := lt_of_le_of_ne hle_connect heq
    let q₁ := q₀.cons p.last hlt
    have heq1 : p.last = q₁.head := rfl
    let r := p.smash q₁ heq1
    have hr_len : r.length = p.length + (q.length + 1) := by simp [r, q₁, q₀]; rfl
    calc (p.length : ℕ∞) + (q.length : ℕ∞) ≤ (r.length : ℕ∞) := by
          rw [hr_len]
          exact_mod_cast (show p.length + q.length ≤ p.length + (q.length + 1) by omega)
      _ ≤ ⨆ s : LTSeries (PrimeSpectrum R), (s.length : ℕ∞) :=
          le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : ℕ∞)) r

/-- Every maximal ideal of `MvPolynomial (Fin n) ℂ` has height `n`. -/
lemma maxIdeal_height_mvPolynomial :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) ℂ)) [M.IsMaximal],
      M.height = (n : ℕ∞) := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have hdim0 : ringKrullDim (MvPolynomial (Fin 0) ℂ) = 0 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), Nat.card_fin]
      simp
    have hle := Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
    rw [hdim0] at hle
    have h0 : M.height ≤ 0 := WithBot.coe_le_coe.mp hle
    exact le_antisymm h0 zero_le
  | succ n ih =>
    intro M hM
    let R' := MvPolynomial (Fin n) ℂ
    let e : MvPolynomial (Fin (n + 1)) ℂ ≃+* Polynomial R' :=
      (MvPolynomial.finSuccEquiv ℂ n).toRingEquiv
    have hdim_tot : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), Nat.card_fin]
      simp
    have hle_n1 : M.height ≤ ((n + 1 : ℕ) : ℕ∞) := by
      have h := Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
      rw [hdim_tot] at h
      exact WithBot.coe_le_coe.mp h
    let P : Ideal (Polynomial R') := M.map e.toRingHom
    have hP_max : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hP_ht : P.height = M.height := height_map_ringEquiv e M
    have : IsJacobsonRing R' := isJacobsonRing_of_finiteType (A := ℂ)
    let q : Ideal R' := P.comap Polynomial.C
    have hq_max : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have hq_ht : q.height = (n : ℕ∞) := ih q
    have hmap_prime : ∀ (p : Ideal R') [p.IsPrime], (p.map Polynomial.C).IsPrime := by
      intro p hp
      have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk p)) =
          p.map Polynomial.C := by
        rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
      rw [← hker]
      exact RingHom.ker_isPrime _
    have hcom_map : ∀ (p : Ideal R'), (p.map Polynomial.C).comap Polynomial.C = p := by
      intro p
      have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk p)) =
          p.map Polynomial.C := by
        rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
      ext a
      rw [Ideal.mem_comap, ← hker, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    have hqC_prime : (q.map Polynomial.C).IsPrime := hmap_prime q
    have hqC_lt_P : q.map Polynomial.C < P := by
      refine lt_of_le_of_ne Ideal.map_comap_le ?_
      intro heq
      have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk q)) =
          q.map Polynomial.C := by
        rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
      let eQ : (Polynomial R' ⧸ q.map Polynomial.C) ≃+* Polynomial (R' ⧸ q) :=
        (Ideal.quotEquivOfEq hker.symm).trans
          (RingHom.quotientKerEquivOfSurjective
            (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective))
      have hfield_P : IsField (Polynomial R' ⧸ q.map Polynomial.C) := by
        rw [heq]
        exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mp hP_max
      have hX_ne : (Polynomial.X : Polynomial (R' ⧸ q)) ≠ 0 := Polynomial.X_ne_zero
      have hpre_ne : eQ.symm Polynomial.X ≠ 0 := fun h0 =>
        hX_ne (by simpa using congrArg eQ h0)
      obtain ⟨g₀, hg₀⟩ := hfield_P.mul_inv_cancel hpre_ne
      have hg : (Polynomial.X : Polynomial (R' ⧸ q)) * eQ g₀ = 1 := by
        have := congrArg eQ hg₀
        simpa [map_mul, eQ.apply_symm_apply] using this
      have hc0 := congrArg (fun f : Polynomial (R' ⧸ q) => f.coeff 0) hg
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_one_zero] at hc0
      exact zero_ne_one hc0
    have hge_n : (n : ℕ∞) ≤ (q.map Polynomial.C).height := by
      rw [← hq_ht]
      change (⟨q, hq_max.isPrime⟩ : PrimeSpectrum R').asIdeal.height ≤
        (⟨q.map Polynomial.C, hqC_prime⟩ : PrimeSpectrum (Polynomial R')).asIdeal.height
      rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight,
        Order.height_le_iff]
      intro s hs_last
      let t : LTSeries (PrimeSpectrum (Polynomial R')) :=
        s.map (fun r => ⟨r.asIdeal.map Polynomial.C, hmap_prime r.asIdeal⟩) (fun a b hab => by
          refine lt_of_le_of_ne (Ideal.map_mono hab.le) ?_
          intro heq
          apply hab.ne
          apply PrimeSpectrum.ext
          have := congrArg (Ideal.comap Polynomial.C) (congrArg PrimeSpectrum.asIdeal heq)
          rwa [hcom_map, hcom_map] at this)
      have ht_last : t.last ≤ ⟨q.map Polynomial.C, hqC_prime⟩ := Ideal.map_mono hs_last
      exact Order.length_le_height ht_last
    have hge_n1 : ((n + 1 : ℕ) : ℕ∞) ≤ P.height := by
      calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by simp
        _ ≤ (q.map Polynomial.C).height + 1 := by gcongr
        _ ≤ P.height := Ideal.height_add_one_le_of_lt_of_isPrime hqC_lt_P
    rw [hP_ht] at hge_n1
    exact le_antisymm hle_n1 hge_n1

/-- In `MvPolynomial (Fin n) ℂ`, every prime `P` satisfies `P.height + dim(R ⧸ P) = n`. -/
lemma mvPolynomial_height_add_dim_quot (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℂ))
    [hP : P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (n : WithBot ℕ∞) := by
  let R := MvPolynomial (Fin n) ℂ
  have hdimR : ringKrullDim R = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), Nat.card_fin]
    simp
  apply le_antisymm
  · rw [← hdimR]
    exact height_add_dim_quot_le_ringKrullDim P
  · obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    have : IsRegularRing R := MvPolynomial.isRegularRing_of_isRegularRing ℂ
    let S := Localization.AtPrime M
    have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization M
    have hdimS : ringKrullDim S = (n : WithBot ℕ∞) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height M S, maxIdeal_height_mvPolynomial n M]
      rfl
    obtain ⟨_, rs, hrs_reg, hrs_len⟩ :=
      isRegularLocalRing_isDomain_and_exists_regular n (S := S) hdimS
    let P_S : Ideal S := P.map (algebraMap R S)
    have hP_S_prime : P_S.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl S P hP
        (Set.disjoint_left.mpr fun x hxM hxP => hxM (hPM hxP))
    have hP_S_ht : P_S.height = P.height := height_map_atPrime P M hPM
    have hht_le_n : P.height ≤ (n : ℕ∞) := by
      have h := Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top
      rw [hdimR] at h
      exact WithBot.coe_le_coe.mp h
    cases hht_eq : P.height with
    | top =>
      rw [hht_eq] at hht_le_n
      exact absurd hht_le_n (not_le_of_gt (ENat.natCast_lt_top n))
    | coe h =>
      have hcm := cm_dim_le_height_add_dim_quot h hdimS ⟨rs, hrs_reg, hrs_len⟩ P_S
        (by rw [hP_S_ht, hht_eq])
      let M' : Ideal (R ⧸ P) := M.map (Ideal.Quotient.mk P)
      have hM'_prime : M'.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hPM)
      have hM'_com : M'.comap (Ideal.Quotient.mk P) = M := by
        have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P)
          Ideal.Quotient.mk_surjective M
        change M'.comap (Ideal.Quotient.mk P) = _ at h
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPM] at h
        exact h
      let e := quotientLocalizationAtPrimeEquiv P M M' hM'_com
      have hdim_quot_le : ringKrullDim (S ⧸ P_S) ≤ ringKrullDim (R ⧸ P) := by
        rw [ringKrullDim_eq_of_ringEquiv e,
          IsLocalization.AtPrime.ringKrullDim_eq_height M' (Localization.AtPrime M')]
        exact Ideal.height_le_ringKrullDim_of_ne_top hM'_prime.ne_top
      calc (n : WithBot ℕ∞) ≤ (h : WithBot ℕ∞) + ringKrullDim (S ⧸ P_S) := hcm
        _ ≤ (h : WithBot ℕ∞) + ringKrullDim (R ⧸ P) := by gcongr

/-- Every finitely generated `ℂ`-algebra domain `B` has finite Krull dimension `d` and satisfies
`Q.height + ringKrullDim (B ⧸ Q) = d` for every prime ideal `Q` of `B`. -/
lemma finiteType_field_catenary {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] :
    ∃ d : ℕ, ringKrullDim B = (d : WithBot ℕ∞) ∧
      ∀ (Q : Ideal B) [Q.IsPrime],
        (Q.height : WithBot ℕ∞) + ringKrullDim (B ⧸ Q) = (d : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := B)
  let n := s.card
  let eFin : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B := MvPolynomial.aeval (fun i => (eFin i : B))
  have hπ_surj : Function.Surjective π := by
    have hrange : π.range = ⊤ := by
      rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
      intro b hb
      exact ⟨MvPolynomial.X (eFin.symm ⟨b, hb⟩), by simp [π]⟩
    intro b
    have : b ∈ π.range := by rw [hrange]; trivial
    exact this
  let R := MvPolynomial (Fin n) ℂ
  let K : Ideal R := RingHom.ker π.toRingHom
  have hK_prime : K.IsPrime := RingHom.ker_isPrime π.toRingHom
  let eB : (R ⧸ K) ≃+* B := (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).toRingEquiv
  have hdimR : ringKrullDim R = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), Nat.card_fin]
    simp
  have hK_le : K.height ≤ (n : ℕ∞) := by
    have h := Ideal.height_le_ringKrullDim_of_ne_top hK_prime.ne_top
    rw [hdimR] at h
    exact WithBot.coe_le_coe.mp h
  cases hK_eq : K.height with
  | top =>
    rw [hK_eq] at hK_le
    exact absurd hK_le (not_le_of_gt (ENat.natCast_lt_top n))
  | coe h =>
    have hh_le : h ≤ n := by rw [hK_eq] at hK_le; exact_mod_cast hK_le
    have hK_sum := mvPolynomial_height_add_dim_quot n K
    rw [hK_eq] at hK_sum
    have hdimRK : ringKrullDim (R ⧸ K) = ((n - h : ℕ) : WithBot ℕ∞) := by
      cases hq : ringKrullDim (R ⧸ K) with
      | bot =>
        have hnt : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK_prime.ne_top
        have hnn := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ K)
        rw [hq] at hnn
        exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
      | coe v =>
        rw [hq] at hK_sum
        have hv : (h : ℕ∞) + v = (n : ℕ∞) := by exact_mod_cast hK_sum
        cases v with
        | top =>
          simp only [add_top] at hv
          exact absurd hv (ENat.top_ne_natCast n)
        | coe m =>
          have hm : h + m = n := by exact_mod_cast hv
          have hm_eq : m = n - h := by omega
          subst hm_eq
          rfl
    have hdimB : ringKrullDim B = ((n - h : ℕ) : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv eB, hdimRK]
    refine ⟨n - h, hdimB, fun Q hQ => ?_⟩
    apply le_antisymm
    · rw [← hdimB]
      exact height_add_dim_quot_le_ringKrullDim Q
    · let P : Ideal R := Q.comap π.toRingHom
      have hP_prime : P.IsPrime := hQ.comap π.toRingHom
      have hKP : K ≤ P := fun x hx => by
        change π.toRingHom x ∈ Q
        rw [RingHom.mem_ker.mp hx]
        exact Q.zero_mem
      have hP_le : P.height ≤ (n : ℕ∞) := by
        have h1 := Ideal.height_le_ringKrullDim_of_ne_top hP_prime.ne_top
        rw [hdimR] at h1
        exact WithBot.coe_le_coe.mp h1
      cases hP_eq : P.height with
      | top =>
        rw [hP_eq] at hP_le
        exact absurd hP_le (not_le_of_gt (ENat.natCast_lt_top n))
      | coe hp =>
        have hhp_le : hp ≤ n := by rw [hP_eq] at hP_le; exact_mod_cast hP_le
        -- Localize R at P: regular local ring of dim hp
        have : IsRegularRing R := MvPolynomial.isRegularRing_of_isRegularRing ℂ
        let R_P := Localization.AtPrime P
        have : IsRegularLocalRing R_P := IsRegularRing.isRegularLocalRing_localization P
        have hdimRP : ringKrullDim R_P = (hp : WithBot ℕ∞) := by
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R_P, hP_eq]
          rfl
        obtain ⟨_, rs, hrs_reg, hrs_len⟩ :=
          isRegularLocalRing_isDomain_and_exists_regular hp (S := R_P) hdimRP
        let K_P : Ideal R_P := K.map (algebraMap R R_P)
        have hK_P_prime : K_P.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl R_P K hK_prime
            (Set.disjoint_left.mpr fun x hxP hxK => hxP (hKP hxK))
        have hK_P_ht : K_P.height = (h : ℕ∞) := by rw [height_map_atPrime K P hKP, hK_eq]
        have hcm := cm_dim_le_height_add_dim_quot h hdimRP ⟨rs, hrs_reg, hrs_len⟩ K_P hK_P_ht.le
        let P' : Ideal (R ⧸ K) := P.map (Ideal.Quotient.mk K)
        have hP'_prime : P'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hKP)
        have hP'_com : P'.comap (Ideal.Quotient.mk K) = P := by
          have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk K)
            Ideal.Quotient.mk_surjective P
          change P'.comap (Ideal.Quotient.mk K) = _ at h1
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hKP] at h1
          exact h1
        have hP'_map_eB : P'.map eB.toRingHom = Q := by
          ext b
          obtain ⟨r, rfl⟩ := hπ_surj b
          rw [Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective]
          constructor
          · rintro ⟨x, hx, hxb⟩
            obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective x
            have hrr : π r' = π r := hxb
            have hr'P : r' ∈ P := by rwa [← hP'_com]
            change π r' ∈ Q at hr'P
            rwa [hrr] at hr'P
          · intro hrQ
            exact ⟨Ideal.Quotient.mk K r, Ideal.mem_map_of_mem _ hrQ, rfl⟩
        have hQ_ht_eq : P'.height = Q.height := by
          rw [← hP'_map_eB, height_map_ringEquiv eB P']
        let eLoc := quotientLocalizationAtPrimeEquiv K P P' hP'_com
        have hdim_RP_K : ringKrullDim (R_P ⧸ K_P) = (Q.height : WithBot ℕ∞) := by
          rw [ringKrullDim_eq_of_ringEquiv eLoc,
            IsLocalization.AtPrime.ringKrullDim_eq_height P' (Localization.AtPrime P'), hQ_ht_eq]
        rw [hdim_RP_K] at hcm
        -- Also R ⧸ P ≃+* B ⧸ Q
        have hquot_BQ : ringKrullDim (R ⧸ P) = ringKrullDim (B ⧸ Q) := by
          let f : R →+* B ⧸ Q := (Ideal.Quotient.mk Q).comp π.toRingHom
          have hf_surj : Function.Surjective f := Ideal.Quotient.mk_surjective.comp hπ_surj
          have hf_ker : RingHom.ker f = P := by
            ext r; simp [f, P, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
          exact ringKrullDim_eq_of_ringEquiv
            ((Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj))
        have hP_sum := mvPolynomial_height_add_dim_quot n P
        rw [hP_eq, hquot_BQ] at hP_sum
        -- Combine hp ≤ h + Q.height and hp + dim(B/Q) = n
        cases hqQ : ringKrullDim (B ⧸ Q) with
        | bot =>
          have hntQ : Nontrivial (B ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
          have hnn := ringKrullDim_nonneg_of_nontrivial (R := B ⧸ Q)
          rw [hqQ] at hnn
          exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
        | coe v =>
          rw [hqQ] at hP_sum
          have hv : (hp : ℕ∞) + v = (n : ℕ∞) := by exact_mod_cast hP_sum
          cases v with
          | top =>
            simp only [add_top] at hv
            exact absurd hv (ENat.top_ne_natCast n)
          | coe m =>
            have hpm : hp + m = n := by exact_mod_cast hv
            cases hQh : Q.height with
            | top =>
              rw [← WithBot.coe_add]
              exact WithBot.coe_le_coe.mpr (by simp)
            | coe qh =>
              rw [hQh] at hcm
              have hcm' : (hp : WithBot ℕ∞) ≤ ((h + qh : ℕ) : WithBot ℕ∞) := by
                simpa [Nat.cast_add] using hcm
              have hcm_nat : hp ≤ h + qh := by exact_mod_cast hcm'
              have hgoal_nat : n - h ≤ qh + m := by omega
              have : ((n - h : ℕ) : WithBot ℕ∞) ≤ ((qh + m : ℕ) : WithBot ℕ∞) := by
                exact_mod_cast hgoal_nat
              simpa [Nat.cast_add] using this

/-- Reducedness is a local property at maximal ideals. -/
lemma isReduced_of_localization_maximal_reduced {B : Type*} [CommRing B]
    (hloc : ∀ (M : Ideal B) [M.IsMaximal], IsReduced (Localization.AtPrime M)) :
    IsReduced B := by
  refine ⟨fun b ⟨m, hm⟩ => ?_⟩
  by_contra hb0
  let ann : Ideal B := (⊥ : Submodule B B).colon {b}
  have hann_ne : ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ ann := by rw [htop]; exact Submodule.mem_top
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] at h1
    exact hb0 h1
  obtain ⟨M, hM_max, hann_le⟩ := Ideal.exists_le_maximal ann hann_ne
  have : IsReduced (Localization.AtPrime M) := hloc M
  have hnil : IsNilpotent (algebraMap B (Localization.AtPrime M) b) :=
    ⟨m, by rw [← map_pow, hm, map_zero]⟩
  have h0 : algebraMap B (Localization.AtPrime M) b = 0 := IsReduced.eq_zero _ hnil
  obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl _ _).mp h0
  have hs_ann : s ∈ ann := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact hsb
  exact hs (hann_le hs_ann)

/-- `topologicalKrullDim (PrimeSpectrum.zeroLocus I) = ringKrullDim (A ⧸ I)`. -/
lemma topologicalKrullDim_zeroLocus {A : Type*} [CommRing A] (I : Ideal A) :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set A)) = ringKrullDim (A ⧸ I) := by
  have hce : Topology.IsClosedEmbedding (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  have hrange : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      PrimeSpectrum.zeroLocus (I : Set A) := by
    ext p
    simp only [Set.mem_range, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · rintro ⟨q, rfl⟩ a ha
      change Ideal.Quotient.mk I a ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact q.asIdeal.zero_mem
    · intro hIp
      have hp' : (p.asIdeal.map (Ideal.Quotient.mk I)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hIp)
      refine ⟨⟨p.asIdeal.map (Ideal.Quotient.mk I), hp'⟩, PrimeSpectrum.ext ?_⟩
      have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective p.asIdeal
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIp] at h
      exact h
  let e : PrimeSpectrum (A ⧸ I) ≃ₜ PrimeSpectrum.zeroLocus (I : Set A) :=
    (hce.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)
  rw [← e.isHomeomorph.topologicalKrullDim_eq, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]

/-- Monotonicity of `topologicalKrullDim` for subspace inclusions. -/
lemma topologicalKrullDim_subset_le {X : Type*} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V) :
    topologicalKrullDim U ≤ topologicalKrullDim V := by
  have hind : Topology.IsInducing (Set.inclusion h) := by
    rw [Topology.isInducing_iff]
    exact (induced_compose (f := Set.inclusion h) (g := Subtype.val) (tγ := inferInstance)).symm
  exact hind.topologicalKrullDim_le

/-- If `ringKrullDim (A ⧸ J) = m` (for `m : ℕ`), there exists a minimal prime `P` of `J` with
`ringKrullDim (A ⧸ P) ≥ m`. -/
lemma exists_minimalPrime_dim_ge {A : Type*} [CommRing A] (J : Ideal A) (hJ : J ≠ ⊤) {m : ℕ}
    (hdim : ringKrullDim (A ⧸ J) = (m : WithBot ℕ∞)) :
    ∃ P ∈ J.minimalPrimes, (m : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) := by
  have hnt : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : Nonempty (PrimeSpectrum (A ⧸ J)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨M, hM_max, hJM⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨P, hP_min, _⟩ := Ideal.exists_minimalPrimes_le (I := J) (J := M) hJM
    have : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_min.1.1.ne_top
    exact ⟨P, hP_min, ringKrullDim_nonneg_of_nontrivial⟩
  · have hsup : (⨆ p : LTSeries (PrimeSpectrum (A ⧸ J)), (p.length : ℕ∞)) = (m : ℕ∞) := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length] at hdim
      exact WithBot.coe_injective hdim
    have hex_p : ∃ p : LTSeries (PrimeSpectrum (A ⧸ J)), m ≤ p.length := by
      by_contra hnot
      push Not at hnot
      have hle : (⨆ p : LTSeries (PrimeSpectrum (A ⧸ J)), (p.length : ℕ∞)) ≤
          ((m - 1 : ℕ) : ℕ∞) :=
        iSup_le fun p => by exact_mod_cast (show p.length ≤ m - 1 by have := hnot p; omega)
      rw [hsup] at hle
      have hnat : m ≤ m - 1 := by exact_mod_cast hle
      omega
    obtain ⟨p, hp_len⟩ := hex_p
    let Q : Ideal A := (p.head).asIdeal.comap (Ideal.Quotient.mk J)
    have hQ_prime : Q.IsPrime := (p.head).isPrime.comap _
    have hJQ : J ≤ Q := fun a ha => by
      change Ideal.Quotient.mk J a ∈ (p.head).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact (p.head).asIdeal.zero_mem
    obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := J) (J := Q) hJQ
    refine ⟨P, hP_min, ?_⟩
    have : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_min.1.1.ne_top
    have : Nonempty (PrimeSpectrum (A ⧸ P)) :=
      PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    have hcast : (m : WithBot ℕ∞) = ((m : ℕ∞) : WithBot ℕ∞) := rfl
    rw [hcast]
    apply WithBot.coe_le_coe.mpr
    let q : LTSeries (PrimeSpectrum (A ⧸ P)) :=
      { length := p.length
        toFun := fun i =>
          let Ri := (p i).asIdeal.comap (Ideal.Quotient.mk J)
          have hPRi : P ≤ Ri := hPQ.trans (Ideal.comap_mono (p.monotone (Fin.zero_le i)))
          ⟨Ri.map (Ideal.Quotient.mk P),
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
              rw [Ideal.mk_ker]; exact hPRi)⟩
        step := fun i => by
          have hlt : (p i.castSucc).asIdeal < (p i.succ).asIdeal := p.step i
          have hPR1 : P ≤ (p i.castSucc).asIdeal.comap (Ideal.Quotient.mk J) :=
            hPQ.trans (Ideal.comap_mono (p.monotone (Fin.zero_le i.castSucc)))
          have hPR2 : P ≤ (p i.succ).asIdeal.comap (Ideal.Quotient.mk J) :=
            hPQ.trans (Ideal.comap_mono (p.monotone (Fin.zero_le i.succ)))
          refine lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hlt.le)) ?_
          intro heq
          apply hlt.ne
          have hc1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P)
            Ideal.Quotient.mk_surjective ((p i.castSucc).asIdeal.comap (Ideal.Quotient.mk J))
          have hc2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P)
            Ideal.Quotient.mk_surjective ((p i.succ).asIdeal.comap (Ideal.Quotient.mk J))
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPR1] at hc1
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPR2] at hc2
          have hcom_eq : (p i.castSucc).asIdeal.comap (Ideal.Quotient.mk J) =
              (p i.succ).asIdeal.comap (Ideal.Quotient.mk J) := by
            rw [← hc1, ← hc2, heq]
          exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective hcom_eq }
    calc (m : ℕ∞) ≤ (q.length : ℕ∞) := by exact_mod_cast hp_len
      _ ≤ ⨆ r : LTSeries (PrimeSpectrum (A ⧸ P)), (r.length : ℕ∞) :=
          le_iSup (fun r : LTSeries (PrimeSpectrum (A ⧸ P)) => (r.length : ℕ∞)) q

/-- Main proof of `mo-271642`: if two smooth closed subvarieties of a smooth affine `ℂ`-variety
have non-transversal locus of codimension `≥ 2` in their intersection, then `I₁ ⊔ I₂` is radical. -/
lemma mo_271642_main_proof
    (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsRegularRing A] (I₁ I₂ : Ideal A) [hI₁ : I₁.IsPrime] [hI₂ : I₂.IsPrime]
    (hreg₁ : IsRegularRing (A ⧸ I₁)) (hreg₂ : IsRegularRing (A ⧸ I₂))
    (hcodim : topologicalKrullDim (OMA.S_mo_271642.nonTransversalLocus I₁ I₂) + 2 ≤
      topologicalKrullDim (OMA.S_mo_271642.intersectionLocus I₁ I₂)) :
    (I₁ ⊔ I₂).radical = I₁ ⊔ I₂ := by
  classical
  by_cases htop : I₁ ⊔ I₂ = ⊤
  · rw [htop, Ideal.radical_top]
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  -- Catenary dimension formulas on A, A / I₁, A / I₂
  obtain ⟨d, hdimA, hcatA⟩ := finiteType_field_catenary (B := A)
  have hI₁_le : I₁.height ≤ (d : ℕ∞) := by
    have h := Ideal.height_le_ringKrullDim_of_ne_top hI₁.ne_top
    rw [hdimA] at h
    exact WithBot.coe_le_coe.mp h
  have hI₂_le : I₂.height ≤ (d : ℕ∞) := by
    have h := Ideal.height_le_ringKrullDim_of_ne_top hI₂.ne_top
    rw [hdimA] at h
    exact WithBot.coe_le_coe.mp h
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁ : ℕ, I₁.height = (c₁ : ℕ∞) := by
    cases h : I₁.height with
    | top => rw [h] at hI₁_le; exact absurd hI₁_le (not_le_of_gt (ENat.natCast_lt_top d))
    | coe c => exact ⟨c, rfl⟩
  obtain ⟨c₂, hc₂_eq⟩ : ∃ c₂ : ℕ, I₂.height = (c₂ : ℕ∞) := by
    cases h : I₂.height with
    | top => rw [h] at hI₂_le; exact absurd hI₂_le (not_le_of_gt (ENat.natCast_lt_top d))
    | coe c => exact ⟨c, rfl⟩
  have hc₁ : c₁ ≤ d := by rw [hc₁_eq] at hI₁_le; exact_mod_cast hI₁_le
  have hc₂ : c₂ ≤ d := by rw [hc₂_eq] at hI₂_le; exact_mod_cast hI₂_le
  have hdim_AI : ∀ (I : Ideal A) [I.IsPrime] {c : ℕ}, c ≤ d → I.height = (c : ℕ∞) →
      ringKrullDim (A ⧸ I) = ((d - c : ℕ) : WithBot ℕ∞) := by
    intro I hI c hc hht
    have hsum := hcatA I
    rw [hht] at hsum
    cases hq : ringKrullDim (A ⧸ I) with
    | bot =>
      have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
      have hnn := ringKrullDim_nonneg_of_nontrivial (R := A ⧸ I)
      rw [hq] at hnn
      exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
    | coe v =>
      rw [hq] at hsum
      have hv : (c : ℕ∞) + v = (d : ℕ∞) := by exact_mod_cast hsum
      cases v with
      | top => simp only [add_top] at hv; exact absurd hv (ENat.top_ne_natCast d)
      | coe m =>
        have : c + m = d := by exact_mod_cast hv
        have hm_eq : m = d - c := by omega
        subst hm_eq
        rfl
  have hdim_AI₁ : ringKrullDim (A ⧸ I₁) = ((d - c₁ : ℕ) : WithBot ℕ∞) := hdim_AI I₁ hc₁ hc₁_eq
  have hdim_AI₂ : ringKrullDim (A ⧸ I₂) = ((d - c₂ : ℕ) : WithBot ℕ∞) := hdim_AI I₂ hc₂ hc₂_eq
  -- Helper: at any maximal ideal M ≥ I₁ ⊔ I₂, S = A_M has dim d, S/Jᵢ is regular of dim d - cᵢ,
  -- and Jᵢ is generated by cᵢ elements.
  have hlocal_data : ∀ (M : Ideal A) [M.IsMaximal], I₁ ⊔ I₂ ≤ M →
      let S := Localization.AtPrime M
      let J₁ := I₁.map (algebraMap A S)
      let J₂ := I₂.map (algebraMap A S)
      ringKrullDim S = (d : WithBot ℕ∞) ∧
        J₁ ≤ maximalIdeal S ∧ J₂ ≤ maximalIdeal S ∧
        IsRegularLocalRing (S ⧸ J₁) ∧ IsRegularLocalRing (S ⧸ J₂) ∧
        ringKrullDim (S ⧸ J₁) = ((d - c₁ : ℕ) : WithBot ℕ∞) ∧
        ringKrullDim (S ⧸ J₂) = ((d - c₂ : ℕ) : WithBot ℕ∞) := by
    intro M hM hsupM
    dsimp only
    let S := Localization.AtPrime M
    have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization M
    have hdimM_quot : ringKrullDim (A ⧸ M) = 0 :=
      ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mp hM)
    have hM_ht : (M.height : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
      have h := hcatA M
      rw [hdimM_quot, add_zero] at h
      exact h
    have hdimS : ringKrullDim S = (d : WithBot ℕ∞) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height M S, hM_ht]
    have hJ_le : ∀ (I : Ideal A), I ≤ M → I.map (algebraMap A S) ≤ maximalIdeal S := by
      intro I hIM
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S M a).mpr (hIM ha)
    have hsub_reg : ∀ (I : Ideal A) [I.IsPrime] {c : ℕ},
        IsRegularRing (A ⧸ I) → ringKrullDim (A ⧸ I) = ((d - c : ℕ) : WithBot ℕ∞) → I ≤ M →
        IsRegularLocalRing (S ⧸ I.map (algebraMap A S)) ∧
          ringKrullDim (S ⧸ I.map (algebraMap A S)) = ((d - c : ℕ) : WithBot ℕ∞) := by
      intro I hI c hregI hdimI hIM
      have : Algebra.FiniteType ℂ (A ⧸ I) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective
      let M' : Ideal (A ⧸ I) := M.map (Ideal.Quotient.mk I)
      have hM'_max : M'.IsMaximal := map_mk_isMaximal hIM
      have hM'_com : M'.comap (Ideal.Quotient.mk I) = M := by
        have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I)
          Ideal.Quotient.mk_surjective M
        change M'.comap (Ideal.Quotient.mk I) = _ at h
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIM] at h
        exact h
      let e := quotientLocalizationAtPrimeEquiv I M M' hM'_com
      have hreg_loc : IsRegularLocalRing (Localization.AtPrime M') :=
        hregI.isRegularLocalRing_localization M'
      have hreg_quot : IsRegularLocalRing (S ⧸ I.map (algebraMap A S)) :=
        IsRegularLocalRing.of_ringEquiv e.symm
      obtain ⟨dI, hdI, hcatI⟩ := finiteType_field_catenary (B := A ⧸ I)
      have hdI_eq : dI = d - c := by
        rw [hdimI] at hdI
        exact_mod_cast hdI.symm
      have hdimM' : ringKrullDim ((A ⧸ I) ⧸ M') = 0 :=
        ringKrullDim_eq_zero_of_isField
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient M').mp hM'_max)
      have hM'_ht : (M'.height : WithBot ℕ∞) = ((d - c : ℕ) : WithBot ℕ∞) := by
        have h := hcatI M'
        rw [hdimM', add_zero, hdI_eq] at h
        exact h
      have hdim_quot : ringKrullDim (S ⧸ I.map (algebraMap A S)) = ((d - c : ℕ) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_of_ringEquiv e,
          IsLocalization.AtPrime.ringKrullDim_eq_height M' (Localization.AtPrime M'), hM'_ht]
      exact ⟨hreg_quot, hdim_quot⟩
    have h1 := hsub_reg I₁ hreg₁ hdim_AI₁ (le_sup_left.trans hsupM)
    have h2 := hsub_reg I₂ hreg₂ hdim_AI₂ (le_sup_right.trans hsupM)
    exact ⟨hdimS, hJ_le I₁ (le_sup_left.trans hsupM), hJ_le I₂ (le_sup_right.trans hsupM),
      h1.1, h2.1, h1.2, h2.2⟩
  -- Identify intersectionLocus I₁ I₂ with PrimeSpectrum.zeroLocus (I₁ ⊔ I₂)
  have hinter_eq : OMA.S_mo_271642.intersectionLocus I₁ I₂ =
      PrimeSpectrum.zeroLocus ((I₁ ⊔ I₂ : Ideal A) : Set A) := by
    ext p
    simp [OMA.S_mo_271642.intersectionLocus, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  have hdimZ_eq : topologicalKrullDim (OMA.S_mo_271642.intersectionLocus I₁ I₂) =
      ringKrullDim (A ⧸ (I₁ ⊔ I₂)) := by
    rw [hinter_eq, topologicalKrullDim_zeroLocus]
  -- Finite dimension of Z
  have hdimZ_le_d : ringKrullDim (A ⧸ (I₁ ⊔ I₂)) ≤ (d : WithBot ℕ∞) := by
    rw [← hdimA]
    exact ringKrullDim_quotient_le (I₁ ⊔ I₂)
  obtain ⟨mZ, hmZ⟩ : ∃ mZ : ℕ, ringKrullDim (A ⧸ (I₁ ⊔ I₂)) = (mZ : WithBot ℕ∞) := by
    cases hq : ringKrullDim (A ⧸ (I₁ ⊔ I₂)) with
    | bot =>
      have : Nontrivial (A ⧸ (I₁ ⊔ I₂)) := Ideal.Quotient.nontrivial_iff.mpr htop
      have hnn := ringKrullDim_nonneg_of_nontrivial (R := A ⧸ (I₁ ⊔ I₂))
      rw [hq] at hnn
      exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
    | coe v =>
      rw [hq] at hdimZ_le_d
      cases v with
      | top =>
        have hbad := WithBot.coe_le_coe.mp hdimZ_le_d
        exact absurd hbad (not_le_of_gt (ENat.natCast_lt_top d))
      | coe m => exact ⟨m, rfl⟩
  -- Key Jacobson lemma: any prime P ≥ I₁ ⊔ I₂ with dim(A / P) ≥ mZ has a transversal maximal M ≥ P
  have hex_trans : ∀ (P : Ideal A) [P.IsPrime], I₁ ⊔ I₂ ≤ P →
      (mZ : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) →
      ∃ (M : Ideal A) (hM : M.IsMaximal), P ≤ M ∧
        OMA.S_mo_271642.IsTransversalAt I₁ I₂ ⟨M, hM.isPrime⟩ := by
    intro P hP hsupP hdimP
    by_contra hno
    push Not at hno
    have hclosed : IsClosed (OMA.S_mo_271642.nonTransversalLocus I₁ I₂) := isClosed_closure
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hclosed
    have hs_sub_P : s ⊆ P := by
      have hjac : P.jacobson = P := (isJacobsonRing_iff_prime_eq.mp inferInstance) P hP
      rw [← hjac, Ideal.jacobson]
      intro a ha
      rw [SetLike.mem_coe, Ideal.mem_sInf]
      intro M ⟨hPM, hM_max⟩
      have hnot_tr : ¬ OMA.S_mo_271642.IsTransversalAt I₁ I₂ ⟨M, hM_max.isPrime⟩ :=
        hno M hM_max hPM
      have hM_in_N : (⟨M, hM_max.isPrime⟩ : PrimeSpectrum A) ∈
          OMA.S_mo_271642.nonTransversalLocus I₁ I₂ :=
        subset_closure ⟨hM_max, hsupP.trans hPM, hnot_tr⟩
      rw [hs, PrimeSpectrum.mem_zeroLocus] at hM_in_N
      exact hM_in_N ha
    have hzero_sub : PrimeSpectrum.zeroLocus (P : Set A) ⊆
        OMA.S_mo_271642.nonTransversalLocus I₁ I₂ := by
      rw [hs]
      exact PrimeSpectrum.zeroLocus_anti_mono hs_sub_P
    have hdim_le : ringKrullDim (A ⧸ P) ≤
        topologicalKrullDim (OMA.S_mo_271642.nonTransversalLocus I₁ I₂) := by
      rw [← topologicalKrullDim_zeroLocus P]
      exact topologicalKrullDim_subset_le hzero_sub
    have hbad : (mZ : WithBot ℕ∞) + 2 ≤ (mZ : WithBot ℕ∞) := by
      calc (mZ : WithBot ℕ∞) + 2 ≤ ringKrullDim (A ⧸ P) + 2 := by gcongr
        _ ≤ topologicalKrullDim (OMA.S_mo_271642.nonTransversalLocus I₁ I₂) + 2 := by gcongr
        _ ≤ topologicalKrullDim (OMA.S_mo_271642.intersectionLocus I₁ I₂) := hcodim
        _ = (mZ : WithBot ℕ∞) := by rw [hdimZ_eq, hmZ]
    have hbad' : ((mZ + 2 : ℕ) : WithBot ℕ∞) ≤ (mZ : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hbad
    have hnat : mZ + 2 ≤ mZ := by exact_mod_cast hbad'
    omega
  -- Find a minimal prime P_max of I₁ ⊔ I₂ with dim(A / P_max) ≥ mZ, hence mZ = d - (c₁ + c₂)!
  obtain ⟨P_max, hPmax_min, hPmax_dim⟩ := exists_minimalPrime_dim_ge (I₁ ⊔ I₂) htop hmZ
  have : P_max.IsPrime := hPmax_min.1.1
  obtain ⟨M₀, hM₀_max, hPmax_M₀, hM₀_tr⟩ := hex_trans P_max hPmax_min.1.2 hPmax_dim
  obtain ⟨hdimS₀, hJ₁₀_le, hJ₂₀_le, hreg₁₀, hreg₂₀, hdim₁₀, hdim₂₀⟩ :=
    hlocal_data M₀ (hPmax_min.1.2.trans hPmax_M₀)
  have : IsRegularLocalRing (Localization.AtPrime M₀) :=
    IsRegularRing.isRegularLocalRing_localization M₀
  obtain ⟨hc_le, hdim_sup₀, _, hdom_sup₀⟩ :=
    isRegularLocalRing_quot_sup_of_disjoint hc₁ hc₂ hdimS₀
      (I₁.map (algebraMap A (Localization.AtPrime M₀)))
      (I₂.map (algebraMap A (Localization.AtPrime M₀)))
      hJ₁₀_le hJ₂₀_le hreg₁₀ hreg₂₀ hdim₁₀ hdim₂₀ hM₀_tr
  -- Since S₀ / (J₁₀ ⊔ J₂₀) is a domain, J₁₀ ⊔ J₂₀ is prime, so P_max · S₀ = J₁₀ ⊔ J₂₀!
  have hsup₀_prime : (I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
      I₂.map (algebraMap A (Localization.AtPrime M₀))).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom_sup₀
  have hPmax_S₀_eq : P_max.map (algebraMap A (Localization.AtPrime M₀)) =
      I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
        I₂.map (algebraMap A (Localization.AtPrime M₀)) := by
    apply le_antisymm
    · have hcom_prime : ((I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
          I₂.map (algebraMap A (Localization.AtPrime M₀))).comap
          (algebraMap A (Localization.AtPrime M₀))).IsPrime := hsup₀_prime.comap _
      have hsup_le_com : I₁ ⊔ I₂ ≤ (I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
          I₂.map (algebraMap A (Localization.AtPrime M₀))).comap
          (algebraMap A (Localization.AtPrime M₀)) := by
        rw [← Ideal.map_sup]
        exact Ideal.le_comap_map
      have hcom_le_Pmax : (I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
          I₂.map (algebraMap A (Localization.AtPrime M₀))).comap
          (algebraMap A (Localization.AtPrime M₀)) ≤ P_max := by
        have hle_S : I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
            I₂.map (algebraMap A (Localization.AtPrime M₀)) ≤
            P_max.map (algebraMap A (Localization.AtPrime M₀)) := by
          rw [← Ideal.map_sup]
          exact Ideal.map_mono hPmax_min.1.2
        have hcom_P := IsLocalization.under_map_of_isPrime_disjoint M₀.primeCompl
          (Localization.AtPrime M₀) hPmax_min.1.1
          (Set.disjoint_left.mpr fun x hxM hx => hxM (hPmax_M₀ hx))
        change (P_max.map (algebraMap A (Localization.AtPrime M₀))).comap
          (algebraMap A (Localization.AtPrime M₀)) = P_max at hcom_P
        rw [← hcom_P]
        exact Ideal.comap_mono hle_S
      have hPmax_le_com : P_max ≤ (I₁.map (algebraMap A (Localization.AtPrime M₀)) ⊔
          I₂.map (algebraMap A (Localization.AtPrime M₀))).comap
          (algebraMap A (Localization.AtPrime M₀)) :=
        hPmax_min.2 ⟨hcom_prime, hsup_le_com⟩ hcom_le_Pmax
      exact Ideal.map_le_iff_le_comap.mpr hPmax_le_com
    · rw [← Ideal.map_sup]
      exact Ideal.map_mono hPmax_min.1.2
  have hmZ_eq : mZ = d - (c₁ + c₂) := by
    have : Algebra.FiniteType ℂ (A ⧸ P_max) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P_max) Ideal.Quotient.mk_surjective
    let M₀' : Ideal (A ⧸ P_max) := M₀.map (Ideal.Quotient.mk P_max)
    have hM₀'_max : M₀'.IsMaximal := map_mk_isMaximal hPmax_M₀
    have hM₀'_com : M₀'.comap (Ideal.Quotient.mk P_max) = M₀ := by
      have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P_max)
        Ideal.Quotient.mk_surjective M₀
      change M₀'.comap (Ideal.Quotient.mk P_max) = _ at h
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPmax_M₀] at h
      exact h
    let e₀ := quotientLocalizationAtPrimeEquiv P_max M₀ M₀' hM₀'_com
    obtain ⟨dP, hdP, hcatP⟩ := finiteType_field_catenary (B := A ⧸ P_max)
    have hdim_M₀' : ringKrullDim ((A ⧸ P_max) ⧸ M₀') = 0 :=
      ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient M₀').mp hM₀'_max)
    have hM₀'_ht : (M₀'.height : WithBot ℕ∞) = (dP : WithBot ℕ∞) := by
      have h := hcatP M₀'
      rw [hdim_M₀', add_zero] at h
      exact h
    have hdP_eq : ringKrullDim (A ⧸ P_max) = ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) := by
      rw [hdP, ← hM₀'_ht,
        ← IsLocalization.AtPrime.ringKrullDim_eq_height M₀' (Localization.AtPrime M₀'),
        ← ringKrullDim_eq_of_ringEquiv e₀, hPmax_S₀_eq, hdim_sup₀]
    have hle1 : (mZ : WithBot ℕ∞) ≤ ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) :=
      hdP_eq ▸ hPmax_dim
    have hge1 : ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) ≤ (mZ : WithBot ℕ∞) := by
      rw [← hmZ, ← hdP_eq]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hPmax_min.1.2)
    have heq_wb : (mZ : WithBot ℕ∞) = ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) := le_antisymm hle1 hge1
    exact_mod_cast heq_wb
  -- Step 5: Every minimal prime P of I₁ ⊔ I₂ has a transversal maximal ideal M' ≥ P
  have hex_trans_min : ∀ P ∈ (I₁ ⊔ I₂).minimalPrimes,
      ∃ (M' : Ideal A) (hM' : M'.IsMaximal), P ≤ M' ∧
        OMA.S_mo_271642.IsTransversalAt I₁ I₂ ⟨M', hM'.isPrime⟩ := by
    intro P hP_min
    have hP_prime : P.IsPrime := hP_min.1.1
    obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal P hP_prime.ne_top
    obtain ⟨hdimS, hJ₁_le, hJ₂_le, hreg₁M, hreg₂M, hdim₁M, hdim₂M⟩ :=
      hlocal_data M (hP_min.1.2.trans hPM)
    let S := Localization.AtPrime M
    have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization M
    obtain ⟨_, l₁, hl₁_len, hl₁_eq⟩ :=
      exists_list_eq_of_isRegularLocalRing_quot hc₁ hdimS _ hJ₁_le hreg₁M hdim₁M
    obtain ⟨_, l₂, hl₂_len, hl₂_eq⟩ :=
      exists_list_eq_of_isRegularLocalRing_quot hc₂ hdimS _ hJ₂_le hreg₂M hdim₂M
    let P_S : Ideal S := P.map (algebraMap A S)
    have hP_S_prime : P_S.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl S P hP_prime
        (Set.disjoint_left.mpr fun x hxM hxP => hxM (hPM hxP))
    have hP_S_min : P_S ∈ (Ideal.span ((l₁ ++ l₂).toFinset : Set S)).minimalPrimes := by
      have hspan_eq : Ideal.span ((l₁ ++ l₂).toFinset : Set S) =
          (I₁ ⊔ I₂).map (algebraMap A S) := by
        have h1 : ((l₁ ++ l₂).toFinset : Set S) = { a | a ∈ l₁ ++ l₂ } := by
          ext a
          simp only [Finset.mem_coe, List.mem_toFinset]
          rfl
        rw [h1]
        change Ideal.ofList (l₁ ++ l₂) = _
        rw [Ideal.ofList_append, hl₁_eq, hl₂_eq, Ideal.map_sup]
      rw [hspan_eq]
      refine ⟨⟨hP_S_prime, Ideal.map_mono hP_min.1.2⟩, fun Q hQ hQP => ?_⟩
      have hQ_com_prime : (Q.comap (algebraMap A S)).IsPrime := hQ.1.comap _
      have hsup_le_Qcom : I₁ ⊔ I₂ ≤ Q.comap (algebraMap A S) :=
        Ideal.map_le_iff_le_comap.mp hQ.2
      have hcom_P := IsLocalization.under_map_of_isPrime_disjoint M.primeCompl S hP_prime
        (Set.disjoint_left.mpr fun x hxM hxP => hxM (hPM hxP))
      change (P.map (algebraMap A S)).comap (algebraMap A S) = P at hcom_P
      have hQcom_le_P : Q.comap (algebraMap A S) ≤ P := hcom_P ▸ Ideal.comap_mono hQP
      have hP_le_Qcom : P ≤ Q.comap (algebraMap A S) :=
        hP_min.2 ⟨hQ_com_prime, hsup_le_Qcom⟩ hQcom_le_P
      have hQ_eq := IsLocalization.map_under M.primeCompl S Q
      change (Q.comap (algebraMap A S)).map (algebraMap A S) = Q at hQ_eq
      rw [← hQ_eq]
      exact Ideal.map_mono hP_le_Qcom
    have hP_ht_le : P.height ≤ ((c₁ + c₂ : ℕ) : ℕ∞) := by
      rw [← height_map_atPrime P M hPM]
      have hkr := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP_S_min
      have hcard : (l₁ ++ l₂).toFinset.card ≤ c₁ + c₂ := by
        calc (l₁ ++ l₂).toFinset.card ≤ (l₁ ++ l₂).length := List.toFinset_card_le _
          _ = c₁ + c₂ := by rw [List.length_append, hl₁_len, hl₂_len]
      exact hkr.trans (by exact_mod_cast hcard)
    have hP_dim_ge : (mZ : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) := by
      rw [hmZ_eq]
      cases hPh : P.height with
      | top => rw [hPh] at hP_ht_le; exact absurd hP_ht_le (not_le_of_gt (ENat.natCast_lt_top _))
      | coe hp =>
        have hhp_le : hp ≤ c₁ + c₂ := by rw [hPh] at hP_ht_le; exact_mod_cast hP_ht_le
        have hdimP := hdim_AI P (hhp_le.trans hc_le) hPh
        rw [hdimP]
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    exact hex_trans P hP_min.1.2 hP_dim_ge
  -- Step 6: Show B = A ⧸ (I₁ ⊔ I₂) is reduced by checking Localization.AtPrime M_B
  let B := A ⧸ (I₁ ⊔ I₂)
  have hB_red : IsReduced B := by
    apply isReduced_of_localization_maximal_reduced
    intro M_B hM_B_max
    let M : Ideal A := M_B.comap (Ideal.Quotient.mk (I₁ ⊔ I₂))
    have hM_max : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hsupM : I₁ ⊔ I₂ ≤ M := fun a ha => by
      change Ideal.Quotient.mk (I₁ ⊔ I₂) a ∈ M_B
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact M_B.zero_mem
    let S := Localization.AtPrime M
    let J₁ := I₁.map (algebraMap A S)
    let J₂ := I₂.map (algebraMap A S)
    let T := S ⧸ (J₁ ⊔ J₂)
    have hJsup_eq : J₁ ⊔ J₂ = (I₁ ⊔ I₂).map (algebraMap A S) := (Ideal.map_sup _ _ _).symm
    let eM : T ≃+* Localization.AtPrime M_B :=
      (Ideal.quotEquivOfEq hJsup_eq).trans (quotientLocalizationAtPrimeEquiv (I₁ ⊔ I₂) M M_B rfl)
    obtain ⟨hdimS, hJ₁_le, hJ₂_le, hreg₁M, hreg₂M, hdim₁M, hdim₂M⟩ := hlocal_data M hsupM
    have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization M
    obtain ⟨_, rsS, hrsS_reg, hrsS_len⟩ :=
      isRegularLocalRing_isDomain_and_exists_regular d (S := S) hdimS
    obtain ⟨_, l₁, hl₁_len, hl₁_eq⟩ :=
      exists_list_eq_of_isRegularLocalRing_quot hc₁ hdimS J₁ hJ₁_le hreg₁M hdim₁M
    obtain ⟨_, l₂, hl₂_len, hl₂_eq⟩ :=
      exists_list_eq_of_isRegularLocalRing_quot hc₂ hdimS J₂ hJ₂_le hreg₂M hdim₂M
    have hofList : Ideal.ofList (l₁ ++ l₂) = J₁ ⊔ J₂ := by
      rw [Ideal.ofList_append, hl₁_eq, hl₂_eq]
    have hmem_l : ∀ a ∈ l₁ ++ l₂, a ∈ maximalIdeal S := fun a ha =>
      (sup_le hJ₁_le hJ₂_le) (hofList ▸ Ideal.subset_span ha)
    -- Dim of T is exactly d - (c₁ + c₂)
    have hdimT_ge : ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim T := by
      have hkr := ringKrullDim_le_ringKrullDim_quot_ofList_add_length (l₁ ++ l₂) hmem_l
      rw [hdimS, hofList, List.length_append, hl₁_len, hl₂_len] at hkr
      have hntT : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr (fun ht =>
        (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (ht ▸ sup_le hJ₁_le hJ₂_le)))
      cases hq : ringKrullDim T with
      | bot =>
        have hnn := ringKrullDim_nonneg_of_nontrivial (R := T)
        rw [hq] at hnn
        exact absurd hnn (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
      | coe v =>
        rw [hq] at hkr
        cases v with
        | top => exact WithBot.coe_le_coe.mpr le_top
        | coe m =>
          have hk' : (d : WithBot ℕ∞) ≤ ((m + (c₁ + c₂) : ℕ) : WithBot ℕ∞) := by
            simpa [Nat.cast_add] using hkr
          have hnat : d ≤ m + (c₁ + c₂) := by exact_mod_cast hk'
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    have hdimT_le : ringKrullDim T ≤ ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv eM,
        IsLocalization.AtPrime.ringKrullDim_eq_height M_B (Localization.AtPrime M_B),
        ← hmZ_eq, ← hmZ]
      exact Ideal.height_le_ringKrullDim_of_ne_top hM_B_max.ne_top
    have hdimT : ringKrullDim T = ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) :=
      le_antisymm hdimT_le hdimT_ge
    -- T is CM by Matsumura 17.4(iii), hence satisfies S₁
    have hntT : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr (fun ht =>
      (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (ht ▸ sup_le hJ₁_le hJ₂_le)))
    have : IsLocalRing T :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (J₁ ⊔ J₂)) Ideal.Quotient.mk_surjective
    have hdim_ofList : ringKrullDim (S ⧸ Ideal.ofList (l₁ ++ l₂)) =
        ((d - (c₁ + c₂) : ℕ) : WithBot ℕ∞) := by
      rw [hofList]; exact hdimT
    obtain ⟨rs_of, hrs_of_reg, hrs_of_len⟩ :=
      cm_quot_of_ofList_dim_eq (c₁ + c₂) hc_le hdimS ⟨rsS, hrsS_reg, hrsS_len⟩
        (l₁ ++ l₂) (by rw [List.length_append, hl₁_len, hl₂_len]) hmem_l hdim_ofList
    let eOf : (S ⧸ Ideal.ofList (l₁ ++ l₂)) ≃+* T := Ideal.quotEquivOfEq hofList
    have hT_cm : ∃ rsT : List T, IsRegular T rsT ∧ rsT.length = d - (c₁ + c₂) :=
      ⟨rs_of.map eOf, isRegular_map_ringEquiv eOf rs_of hrs_of_reg, by simp [hrs_of_len]⟩
    have hT_red : IsReduced T := by
      apply isReduced_of_associatedPrimes_minimal_and_loc_reduced
        (fun Q hQ => cm_associatedPrimes_minimal hdimT hT_cm hQ)
      intro Q hQ_prime hQ_min
      -- Transport Q to Localization.AtPrime M_B and contract to B and A
      let Q_L : Ideal (Localization.AtPrime M_B) := Q.map eM.toRingHom
      have hQ_L_prime : Q_L.IsPrime := Ideal.map_isPrime_of_equiv eM
      let P_B : Ideal B := Q_L.comap (algebraMap B (Localization.AtPrime M_B))
      have hP_B_prime : P_B.IsPrime := hQ_L_prime.comap _
      let P : Ideal A := P_B.comap (Ideal.Quotient.mk (I₁ ⊔ I₂))
      have hP_prime : P.IsPrime := hP_B_prime.comap _
      have hsupP : I₁ ⊔ I₂ ≤ P := fun a ha => by
        change Ideal.Quotient.mk (I₁ ⊔ I₂) a ∈ P_B
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact P_B.zero_mem
      have hP_B_le_M_B : P_B ≤ M_B := by
        intro x hx
        by_contra hxM
        have hu : IsUnit (algebraMap B (Localization.AtPrime M_B) x) :=
          IsLocalization.map_units (Localization.AtPrime M_B) (⟨x, hxM⟩ : M_B.primeCompl)
        exact hQ_L_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q_L hx hu)
      have hP_min : P ∈ (I₁ ⊔ I₂).minimalPrimes := by
        refine ⟨⟨hP_prime, hsupP⟩, fun P' hP' hP'P => ?_⟩
        have : P'.IsPrime := hP'.1
        let P'_B : Ideal B := P'.map (Ideal.Quotient.mk (I₁ ⊔ I₂))
        have hP'_B_prime : P'_B.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hP'.2)
        have hP'_B_com : P'_B.comap (Ideal.Quotient.mk (I₁ ⊔ I₂)) = P' := by
          have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (I₁ ⊔ I₂))
            Ideal.Quotient.mk_surjective P'
          change P'_B.comap (Ideal.Quotient.mk (I₁ ⊔ I₂)) = _ at h
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hP'.2] at h
          exact h
        have hP'_B_le : P'_B ≤ P_B := Ideal.map_le_iff_le_comap.mpr hP'P
        let Q'_L : Ideal (Localization.AtPrime M_B) :=
          P'_B.map (algebraMap B (Localization.AtPrime M_B))
        have hQ'_L_prime : Q'_L.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint M_B.primeCompl _ P'_B hP'_B_prime
            (Set.disjoint_left.mpr fun x hxM hx => hxM ((hP'_B_le.trans hP_B_le_M_B) hx))
        have hQ'_L_le : Q'_L ≤ Q_L := by
          have hmap := IsLocalization.map_under M_B.primeCompl (Localization.AtPrime M_B) Q_L
          change (Q_L.comap (algebraMap B (Localization.AtPrime M_B))).map
            (algebraMap B (Localization.AtPrime M_B)) = Q_L at hmap
          rw [← hmap]
          exact Ideal.map_mono hP'_B_le
        let Q' : Ideal T := Q'_L.comap eM.toRingHom
        have hQ'_prime : Q'.IsPrime := hQ'_L_prime.comap _
        have hQ'_le_Q : Q' ≤ Q := by
          have hcm : Q_L.comap eM.toRingHom = Q := by
            ext x
            rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective eM.toRingHom eM.surjective]
            exact ⟨fun ⟨y, hy, hyx⟩ => eM.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
          rw [← hcm]
          exact Ideal.comap_mono hQ'_L_le
        have hQ_le_Q' : Q ≤ Q' := hQ_min.2 ⟨hQ'_prime, bot_le⟩ hQ'_le_Q
        have hQ_L_le : Q_L ≤ Q'_L := by
          rw [Ideal.map_le_iff_le_comap]
          exact hQ_le_Q'
        have hP_B_le : P_B ≤ P'_B := by
          have hcm := IsLocalization.under_map_of_isPrime_disjoint M_B.primeCompl
            (Localization.AtPrime M_B) hP'_B_prime
            (Set.disjoint_left.mpr fun x hxM hx => hxM ((hP'_B_le.trans hP_B_le_M_B) hx))
          change Q'_L.comap (algebraMap B (Localization.AtPrime M_B)) = P'_B at hcm
          rw [← hcm]
          exact Ideal.comap_mono hQ_L_le
        rw [← hP'_B_com]
        exact Ideal.comap_mono hP_B_le
      -- P has a transversal maximal ideal M' ≥ P where S' / (J₁' ⊔ J₂') is a domain!
      obtain ⟨M', hM'_max, hPM', hM'_tr⟩ := hex_trans_min P hP_min
      obtain ⟨hdimS', hJ₁'_le, hJ₂'_le, hreg₁', hreg₂', hdim₁', hdim₂'⟩ :=
        hlocal_data M' (hsupP.trans hPM')
      have : IsRegularLocalRing (Localization.AtPrime M') :=
        IsRegularRing.isRegularLocalRing_localization M'
      obtain ⟨_, _, _, hdom'⟩ :=
        isRegularLocalRing_quot_sup_of_disjoint hc₁ hc₂ hdimS'
          (I₁.map (algebraMap A (Localization.AtPrime M')))
          (I₂.map (algebraMap A (Localization.AtPrime M')))
          hJ₁'_le hJ₂'_le hreg₁' hreg₂' hdim₁' hdim₂' hM'_tr
      let M'_B : Ideal B := M'.map (Ideal.Quotient.mk (I₁ ⊔ I₂))
      have hM'_B_max : M'_B.IsMaximal := map_mk_isMaximal (hsupP.trans hPM')
      have hM'_B_com : M'_B.comap (Ideal.Quotient.mk (I₁ ⊔ I₂)) = M' := by
        have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (I₁ ⊔ I₂))
          Ideal.Quotient.mk_surjective M'
        change M'_B.comap (Ideal.Quotient.mk (I₁ ⊔ I₂)) = _ at h
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (hsupP.trans hPM')] at h
        exact h
      let eM' : (Localization.AtPrime M' ⧸
          (I₁.map (algebraMap A (Localization.AtPrime M')) ⊔
            I₂.map (algebraMap A (Localization.AtPrime M')))) ≃+*
          Localization.AtPrime M'_B :=
        (Ideal.quotEquivOfEq (Ideal.map_sup _ _ _).symm).trans
          (quotientLocalizationAtPrimeEquiv (I₁ ⊔ I₂) M' M'_B hM'_B_com)
      have : IsDomain (Localization.AtPrime M'_B) := eM'.symm.toMulEquiv.isDomain _
      have hP_B_le_M'_B : P_B ≤ M'_B := by
        intro b hb
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        have haP : a ∈ P := hb
        exact Ideal.mem_map_of_mem _ (hPM' haP)
      let Q'_L : Ideal (Localization.AtPrime M'_B) :=
        P_B.map (algebraMap B (Localization.AtPrime M'_B))
      have hQ'_L_prime : Q'_L.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint M'_B.primeCompl _ P_B hP_B_prime
          (Set.disjoint_left.mpr fun x hxM hx => hxM (hP_B_le_M'_B hx))
      have hQ'_L_com : Q'_L.comap (algebraMap B (Localization.AtPrime M'_B)) = P_B :=
        IsLocalization.under_map_of_isPrime_disjoint M'_B.primeCompl _ hP_B_prime
          (Set.disjoint_left.mpr fun x hxM hx => hxM (hP_B_le_M'_B hx))
      have hloc_Q_L : IsLocalization.AtPrime (Localization.AtPrime Q_L) P_B :=
        IsLocalization.isLocalization_atPrime_localization_atPrime M_B.primeCompl Q_L
      have hloc_Q'_L : IsLocalization.AtPrime (Localization.AtPrime Q'_L) P_B := by
        change IsLocalization P_B.primeCompl (Localization.AtPrime Q'_L)
        have hsub_eq : P_B.primeCompl =
            (Q'_L.comap (algebraMap B (Localization.AtPrime M'_B))).primeCompl := by
          ext x
          change x ∉ P_B ↔ x ∉ Q'_L.comap (algebraMap B (Localization.AtPrime M'_B))
          rw [hQ'_L_com]
        rw [hsub_eq]
        exact IsLocalization.isLocalization_atPrime_localization_atPrime M'_B.primeCompl Q'_L
      have hQ_com_eM : Q = Q_L.comap eM.toRingHom := by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective eM.toRingHom eM.surjective]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => eM.injective hyx ▸ hy⟩
      let eQ1 : Localization.AtPrime Q ≃+* Localization.AtPrime Q_L :=
        IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := Q_L.primeCompl)
          (Localization.AtPrime Q) (Localization.AtPrime Q_L) eM (by
            ext y
            simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
            constructor
            · rintro ⟨x, hx, rfl⟩ hmem
              exact hx (hQ_com_eM ▸ hmem)
            · intro hy
              refine ⟨eM.symm y, fun hmem => hy ?_, eM.apply_symm_apply y⟩
              have h1 : eM.symm y ∈ Q_L.comap eM.toRingHom := hQ_com_eM ▸ hmem
              have h2 : eM (eM.symm y) ∈ Q_L := h1
              rwa [eM.apply_symm_apply] at h2)
      let eQ2 : Localization.AtPrime Q_L ≃+* Localization.AtPrime Q'_L :=
        (IsLocalization.algEquiv P_B.primeCompl
          (Localization.AtPrime Q_L) (Localization.AtPrime Q'_L)).toRingEquiv
      let eQ : Localization.AtPrime Q ≃+* Localization.AtPrime Q'_L := eQ1.trans eQ2
      have hdom_Q'_L : IsDomain (Localization.AtPrime Q'_L) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ Q'_L.primeCompl_le_nonZeroDivisors
      have hdom_Q : IsDomain (Localization.AtPrime Q) := eQ.toMulEquiv.isDomain _
      infer_instance
    refine ⟨fun x hx => ?_⟩
    have hx' : IsNilpotent (eM.symm x) := hx.map eM.symm
    have h0 : eM.symm x = 0 := IsReduced.eq_zero _ hx'
    exact eM.symm.injective (by rwa [map_zero])
  exact ((Ideal.isRadical_iff_quotient_reduced (I₁ ⊔ I₂)).mpr hB_red).radical

end Section3And5

end OMA.S_mo_271642_proof

theorem OMA.solution : type_of% @OMA.S_mo_271642.main :=
  OMA.S_mo_271642_proof.mo_271642_main_proof
