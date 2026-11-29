import OMAStatements.S_oeis_a124197
import Mathlib

namespace A124
open Finset
open OMA.S_oeis_a124197

/-- good subsets of the interval `lo..hi` -/
def G (lo hi : ℕ) : Finset (Finset ℕ) := (Icc lo hi).powerset.filter Good

theorem a_G (n : ℕ) : a n = (G 1 n).card := rfl

theorem good_shift (S : Finset ℕ) : Good (S.map (addRightEmbedding 1)) ↔ Good S := by
  constructor
  · intro h x hx y hy hxy he
    have hx' : x + 1 ∈ S.map (addRightEmbedding 1) := mem_map.2 ⟨x, hx, rfl⟩
    have hy' : y + 1 ∈ S.map (addRightEmbedding 1) := mem_map.2 ⟨y, hy, rfl⟩
    have he' : Even (x + 1 + (y + 1)) := by
      rw [Nat.even_iff] at he ⊢
      omega
    have hm := h (x + 1) hx' (y + 1) hy' (by omega) he'
    obtain ⟨z, hz, hzz⟩ := mem_map.1 hm
    have hzz' : z + 1 = (x + 1 + (y + 1)) / 2 := hzz
    have hzq : z = (x + y) / 2 := by
      rw [Nat.even_iff] at he
      omega
    rw [← hzq]
    exact hz
  · intro h x hx y hy hxy he
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    have hxy' : x' + 1 < y' + 1 := hxy
    have he1 : Even (x' + 1 + (y' + 1)) := he
    have he' : Even (x' + y') := by
      rw [Nat.even_iff] at he1 ⊢
      omega
    have hm := h x' hx' y' hy' (by omega) he'
    have hq : (x' + y') / 2 + 1 = (x' + 1 + (y' + 1)) / 2 := by
      rw [Nat.even_iff] at he'
      omega
    have hgoal : (x' + 1 + (y' + 1)) / 2 ∈ S.map (addRightEmbedding 1) :=
      mem_map.2 ⟨(x' + y') / 2, hm, hq⟩
    exact hgoal

theorem shift_back (T : Finset ℕ) (h : ∀ x ∈ T, 1 ≤ x) :
    (T.image (fun x => x - 1)).map (addRightEmbedding 1) = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_map.1 hx
    obtain ⟨z, hz, hzy⟩ := mem_image.1 hy
    have h1 := h z hz
    have e1 : z - 1 = y := hzy
    have e2 : y + 1 = x := hyx
    have e3 : x = z := by omega
    rw [e3]
    exact hz
  · intro hx
    have h1 := h x hx
    have e : x - 1 + 1 = x := by omega
    exact mem_map.2 ⟨x - 1, mem_image.2 ⟨x, hx, rfl⟩, e⟩

theorem G_shift (lo hi : ℕ) : (G (lo + 1) (hi + 1)).card = (G lo hi).card := by
  symm
  refine card_bij (fun S _ => S.map (addRightEmbedding 1)) ?_ ?_ ?_
  · intro S hS
    simp only [G, mem_filter, mem_powerset] at hS ⊢
    refine ⟨?_, (good_shift S).2 hS.2⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_map.1 hx
    have e : y + 1 = x := hyx
    have h1 := mem_Icc.1 (hS.1 hy)
    have key : lo + 1 ≤ x ∧ x ≤ hi + 1 := by omega
    exact mem_Icc.2 key
  · intro S _ T _ h
    exact map_injective _ h
  · intro T hT
    simp only [G, mem_filter, mem_powerset] at hT
    have h1 : ∀ x ∈ T, 1 ≤ x := fun x hx => by
      have := mem_Icc.1 (hT.1 hx)
      omega
    have hb := shift_back T h1
    refine ⟨T.image (fun x => x - 1), ?_, hb⟩
    simp only [G, mem_filter, mem_powerset]
    refine ⟨?_, (good_shift _).1 (by rw [hb]; exact hT.2)⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    have e : y - 1 = x := hyx
    have h2 := mem_Icc.1 (hT.1 hy)
    have key : lo ≤ x ∧ x ≤ hi := by omega
    exact mem_Icc.2 key

theorem G_top (lo hi N : ℕ) (h : N = hi + 1) : (G lo N).filter (fun S => N ∉ S) = G lo hi := by
  subst h
  ext S
  simp only [G, mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨hs, hg⟩, hn⟩
    refine ⟨fun x hx => ?_, hg⟩
    have h1 := mem_Icc.1 (hs hx)
    have h2 : x ≠ hi + 1 := fun h => hn (by rw [← h]; exact hx)
    have key : lo ≤ x ∧ x ≤ hi := by omega
    exact mem_Icc.2 key
  · rintro ⟨hs, hg⟩
    refine ⟨⟨fun x hx => ?_, hg⟩, fun h => ?_⟩
    · have h1 := mem_Icc.1 (hs hx)
      have key : lo ≤ x ∧ x ≤ hi + 1 := by omega
      exact mem_Icc.2 key
    · have h1 := mem_Icc.1 (hs h)
      omega

theorem G_bot (lo lo' hi : ℕ) (h : lo' = lo + 1) : (G lo hi).filter (fun S => lo ∉ S) = G lo' hi := by
  subst h
  ext S
  simp only [G, mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨hs, hg⟩, hn⟩
    refine ⟨fun x hx => ?_, hg⟩
    have h1 := mem_Icc.1 (hs hx)
    have h2 : x ≠ lo := fun h => hn (by rw [← h]; exact hx)
    have key : lo + 1 ≤ x ∧ x ≤ hi := by omega
    exact mem_Icc.2 key
  · rintro ⟨hs, hg⟩
    refine ⟨⟨fun x hx => ?_, hg⟩, fun h => ?_⟩
    · have h1 := mem_Icc.1 (hs hx)
      have key : lo ≤ x ∧ x ≤ hi := by omega
      exact mem_Icc.2 key
    · have h1 := mem_Icc.1 (hs h)
      omega

theorem split (F : Finset (Finset ℕ)) (e : ℕ) :
    F.card = (F.filter (fun S => e ∈ S)).card + (F.filter (fun S => e ∉ S)).card := by
  first
    | exact (Finset.filter_card_add_filter_neg_card_eq_card (fun S => e ∈ S)).symm
    | exact (Finset.card_filter_add_card_filter_not (fun S => e ∈ S)).symm
    | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg F F (fun S => e ∈ S)),
        Finset.filter_union_filter_neg_eq])
    | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not F F (fun S => e ∈ S)),
        Finset.filter_union_filter_not_eq])

/-- the arithmetic progression `1, 1 + d, ..., 1 + d K` -/
abbrev AP2 (d K : ℕ) : Finset ℕ := (range (K + 1)).image (fun i => 1 + d * i)

theorem AP2_good (d K : ℕ) (hodd : Odd d) : Good (AP2 d K) := by
  intro x hx y hy hxy he
  obtain ⟨i, hi, hix⟩ := mem_image.1 hx
  obtain ⟨j, hj, hjy⟩ := mem_image.1 hy
  have ex : 1 + d * i = x := hix
  have ey : 1 + d * j = y := hjy
  have hij : i < j := by
    by_contra h
    have := Nat.mul_le_mul_left d (Nat.le_of_not_lt h)
    omega
  have hev : Even (i + j) := by
    by_contra h
    have ho : Odd (d * (i + j)) := hodd.mul (Nat.not_even_iff_odd.1 h)
    rw [Nat.mul_add] at ho
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨m, hm⟩ := hev
  have h1 : d * i + d * j = d * m + d * m := by rw [← Nat.mul_add, ← Nat.mul_add, hm]
  have hmid : 1 + d * m = (x + y) / 2 := by omega
  have hjr := mem_range.1 hj
  exact mem_image.2 ⟨m, mem_range.2 (by omega), hmid⟩

theorem AP2_sub (n d K : ℕ) (hK : d * K = n + 1) : AP2 d K ⊆ Icc 1 (n + 2) := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := mem_image.1 hx
  have ex : 1 + d * i = x := hix
  have := Nat.mul_le_mul_left d (Nat.lt_succ_iff.1 (mem_range.1 hi))
  have key : 1 ≤ x ∧ x ≤ n + 2 := by omega
  exact mem_Icc.2 key

theorem AP2_inj (n d K d' K' : ℕ) (h : d * K = n + 1) (h' : d' * K' = n + 1)
    (he : AP2 d K = AP2 d' K') : d ∣ d' := by
  have hK' : 1 ≤ K' := by
    rcases Nat.eq_zero_or_pos K' with rfl | hp
    · rw [Nat.mul_zero] at h'
      omega
    · exact hp
  have e1 : 1 + d' * 1 = 1 + d' := by omega
  have hm : 1 + d' ∈ AP2 d' K' := mem_image.2 ⟨1, mem_range.2 (by omega), e1⟩
  rw [← he] at hm
  obtain ⟨i, _, hi⟩ := mem_image.1 hm
  have hi' : 1 + d * i = 1 + d' := hi
  exact ⟨i, by omega⟩

theorem char (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 (n + 2)) (hg : Good S) (h1 : 1 ∈ S)
    (hN : n + 2 ∈ S) : ∃ d K, Odd d ∧ d * K = n + 1 ∧ S = AP2 d K := by
  classical
  have hb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n + 2 := fun x hx => mem_Icc.1 (hs hx)
  have next : ∀ t, t < n + 2 → ∃ u, (u ∈ S ∧ t < u) ∧ ∀ v, v < u → ¬(v ∈ S ∧ t < v) := by
    intro t ht
    have h : ∃ u, u ∈ S ∧ t < u := ⟨n + 2, hN, ht⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun v hv => Nat.find_min h hv⟩
  have mid : ∀ x ∈ S, ∀ y ∈ S, x < y → (x + y) % 2 = 0 → (x + y) / 2 ∈ S :=
    fun x hx y hy hxy he => hg x hx y hy hxy (Nat.even_iff.2 he)
  obtain ⟨u0, ⟨hu0, h1u0⟩, hmin0⟩ := next 1 (by omega)
  have hpar0 : (1 + u0) % 2 = 1 := by
    by_contra h
    have hm := mid 1 h1 u0 hu0 h1u0 (by omega)
    exact hmin0 ((1 + u0) / 2) (by omega) ⟨hm, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, u0 = 1 + d := ⟨u0 - 1, by omega⟩
  subst hd
  have hdodd : d % 2 = 1 := by omega
  have inv : ∀ k, (k = 0 ∨ 1 + d * (k - 1) < n + 2) →
      (∀ j, j ≤ k → 1 + d * j ∈ S) ∧ (∀ x ∈ S, x < 1 + d * k → ∃ j, j < k ∧ x = 1 + d * j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j hj => ?_, fun x hx hlt => ?_⟩
      · obtain rfl : j = 0 := by omega
        rw [Nat.mul_zero]
        exact h1
      · rw [Nat.mul_zero] at hlt
        have := (hb x hx).1
        omega
    | succ k ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨fun j hj => ?_, fun x hx hlt => ?_⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hjp
          · rw [Nat.mul_zero]
            exact h1
          · obtain rfl : j = 1 := by omega
            rw [Nat.mul_one]
            exact hu0
        · have e : 1 + d * (0 + 1) = 1 + d := by omega
          rw [e] at hlt
          rcases Nat.lt_or_ge 1 x with h | h
          · exact absurd ⟨hx, h⟩ (hmin0 x hlt)
          · have := (hb x hx).1
            exact ⟨0, by omega, by omega⟩
      | succ k' =>
        have m1 : d * (k' + 1) = d * k' + d := Nat.mul_succ d k'
        have m2 : d * (k' + 1 + 1) = d * (k' + 1) + d := Nat.mul_succ d (k' + 1)
        have e0 : k' + 1 + 1 - 1 = k' + 1 := by omega
        have e1 : k' + 1 - 1 = k' := by omega
        have hk' : 1 + d * (k' + 1) < n + 2 := by
          rcases hk with h | h
          · omega
          · rw [e0] at h
            exact h
        have hpre : k' + 1 = 0 ∨ 1 + d * (k' + 1 - 1) < n + 2 := by
          right
          rw [e1]
          omega
        obtain ⟨ihm, ihb⟩ := ih hpre
        have hs_ : 1 + d * k' ∈ S := ihm k' (by omega)
        have ht : 1 + d * (k' + 1) ∈ S := ihm (k' + 1) (le_refl _)
        obtain ⟨u, ⟨hu, htu⟩, hmin⟩ := next (1 + d * (k' + 1)) hk'
        have hpar : (1 + d * (k' + 1) + u) % 2 = 1 := by
          by_contra h
          have hm := mid _ ht u hu htu (by omega)
          exact hmin ((1 + d * (k' + 1) + u) / 2) (by omega) ⟨hm, by omega⟩
        have hpar2 : (1 + d * k' + u) % 2 = 0 := by omega
        have hm2 := mid (1 + d * k') hs_ u hu (by omega) hpar2
        have hueq : u = 1 + d * (k' + 1) + d := by
          rcases Nat.lt_trichotomy ((1 + d * k' + u) / 2) (1 + d * (k' + 1)) with hlt | heq | hgt
          · obtain ⟨j, hj, hje⟩ := ihb _ hm2 hlt
            have := Nat.mul_le_mul_left d (Nat.lt_succ_iff.1 hj)
            omega
          · omega
          · exact absurd ⟨hm2, hgt⟩ (hmin _ (by omega))
        refine ⟨fun j hj => ?_, fun x hx hlt => ?_⟩
        · rcases Nat.lt_or_ge j (k' + 2) with h | h
          · exact ihm j (by omega)
          · obtain rfl : j = k' + 1 + 1 := by omega
            have e : 1 + d * (k' + 1 + 1) = u := by omega
            rw [e]
            exact hu
        · rcases Nat.lt_trichotomy x (1 + d * (k' + 1)) with h | h | h
          · obtain ⟨j, hj, hje⟩ := ihb x hx h
            exact ⟨j, by omega, hje⟩
          · exact ⟨k' + 1, by omega, h⟩
          · exact absurd ⟨hx, h⟩ (hmin x (by omega))
  have hd1 : 1 ≤ d := by omega
  have hex : ∃ k, n + 2 ≤ 1 + d * k := ⟨n + 2, by
    have := Nat.mul_le_mul_right (n + 2) hd1
    omega⟩
  obtain ⟨K, hK, hKmin⟩ : ∃ K, n + 2 ≤ 1 + d * K ∧ ∀ k, k < K → ¬(n + 2 ≤ 1 + d * k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · rw [Nat.mul_zero] at hK
      omega
    · exact ⟨K - 1, by omega⟩
  have hprev := hKmin K' (by omega)
  have e1 : K' + 1 - 1 = K' := by omega
  have hpre : K' + 1 = 0 ∨ 1 + d * (K' + 1 - 1) < n + 2 := by
    right
    rw [e1]
    omega
  obtain ⟨im, ib⟩ := inv (K' + 1) hpre
  have htop := (hb _ (im (K' + 1) (le_refl _))).2
  have hKeq : d * (K' + 1) = n + 1 := by omega
  refine ⟨d, K' + 1, Nat.odd_iff.2 hdodd, hKeq, ?_⟩
  ext x
  constructor
  · intro hx
    have hx2 := (hb x hx).2
    rcases Nat.lt_or_ge x (1 + d * (K' + 1)) with h | h
    · obtain ⟨j, hj, hje⟩ := ib x hx h
      exact mem_image.2 ⟨j, mem_range.2 (by omega), hje.symm⟩
    · have e : 1 + d * (K' + 1) = x := by omega
      exact mem_image.2 ⟨K' + 1, mem_range.2 (by omega), e⟩
  · intro hx
    obtain ⟨j, hj, hje⟩ := mem_image.1 hx
    have e : 1 + d * j = x := hje
    rw [← e]
    exact im j (by have := mem_range.1 hj; omega)

theorem both_eq (n : ℕ) :
    ((G 1 (n + 2)).filter (fun S => n + 2 ∈ S)).filter (fun S => 1 ∈ S) =
      ((n + 1).divisors.filter Odd).image (fun d => AP2 d ((n + 1) / d)) := by
  ext S
  constructor
  · intro hS
    obtain ⟨hS1, h1⟩ := mem_filter.1 hS
    obtain ⟨hS2, hN⟩ := mem_filter.1 hS1
    obtain ⟨hS3, hg⟩ := mem_filter.1 hS2
    obtain ⟨d, K, hodd, hK, rfl⟩ := char n S (mem_powerset.1 hS3) hg h1 hN
    have hdpos : 0 < d := by
      rcases hodd with ⟨c, rfl⟩
      omega
    refine mem_image.2 ⟨d, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Dvd.intro K hK, by omega⟩, hodd⟩, ?_⟩
    have e : (n + 1) / d = K := by
      rw [← hK]
      exact Nat.mul_div_cancel_left K hdpos
    show AP2 d ((n + 1) / d) = AP2 d K
    rw [e]
  · intro hS
    obtain ⟨d, hd, hdS⟩ := mem_image.1 hS
    have hdS' : AP2 d ((n + 1) / d) = S := hdS
    obtain ⟨hdiv, hodd⟩ := mem_filter.1 hd
    have hK : d * ((n + 1) / d) = n + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
    rw [← hdS']
    generalize (n + 1) / d = K at hK
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (AP2_sub n d K hK), AP2_good d K hodd⟩, ?_⟩, ?_⟩
    · have e : 1 + d * K = n + 2 := by omega
      exact mem_image.2 ⟨K, mem_range.2 (by omega), e⟩
    · have e : 1 + d * 0 = 1 := by omega
      exact mem_image.2 ⟨0, mem_range.2 (by omega), e⟩

theorem both_card (n : ℕ) :
    (((G 1 (n + 2)).filter (fun S => n + 2 ∈ S)).filter (fun S => 1 ∈ S)).card = a001227 (n + 1) := by
  rw [both_eq]
  unfold a001227
  refine card_image_of_injOn ?_
  intro d hd d' hd' he
  have hd2 := (mem_filter.1 (mem_coe.1 hd)).1
  have hd2' := (mem_filter.1 (mem_coe.1 hd')).1
  have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
  have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2')
  have he' : AP2 d ((n + 1) / d) = AP2 d' ((n + 1) / d') := he
  exact Nat.dvd_antisymm (AP2_inj n d _ d' _ h1 h2 he') (AP2_inj n d' _ d _ h2 h1 he'.symm)

theorem main' (n : ℕ) : (a (n + 2) : ℤ) - 2 * a (n + 1) + a n = a001227 (n + 1) := by
  have e1 := split (G 1 (n + 2)) (n + 2)
  rw [G_top 1 (n + 1) (n + 2) rfl] at e1
  have e2 := split ((G 1 (n + 2)).filter (fun S => n + 2 ∈ S)) 1
  have e3 : ((G 1 (n + 2)).filter (fun S => n + 2 ∈ S)).filter (fun S => 1 ∉ S) =
      (G 2 (n + 2)).filter (fun S => n + 2 ∈ S) := by
    rw [filter_comm, G_bot 1 2 (n + 2) rfl]
  rw [e3, both_card] at e2
  have e4 := split (G 2 (n + 2)) (n + 2)
  rw [G_top 2 (n + 1) (n + 2) rfl] at e4
  have e5 : (G 2 (n + 2)).card = (G 1 (n + 1)).card := G_shift 1 (n + 1)
  have e6 : (G 2 (n + 1)).card = (G 1 n).card := G_shift 1 n
  rw [a_G, a_G, a_G]
  omega

end A124

theorem OMA.solution : type_of% @OMA.S_oeis_a124197.main := fun n => A124.main' n
