import OMAReductions.R_mo_425311_R1

open OMA.S_mo_425311

private def linear (u v z : Lattice) : Lattice :=
  (z.1 * u.1 + z.2 * v.1, z.1 * u.2 + z.2 * v.2)

private lemma linear_add (u v x y : Lattice) :
    linear u v (x + y) = linear u v x + linear u v y := by
  ext <;> dsimp [linear] <;> ring

private lemma linear_inj {u v : Lattice} (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Injective (linear u v) := by
  intro x y hxy
  have hx1 : x.1 * u.1 + x.2 * v.1 = y.1 * u.1 + y.2 * v.1 := congrArg Prod.fst hxy
  have hx2 : x.1 * u.2 + x.2 * v.2 = y.1 * u.2 + y.2 * v.2 := congrArg Prod.snd hxy
  have h1 : (x.1 - y.1) * (u.1 * v.2 - u.2 * v.1) = 0 := by
    linear_combination v.2 * hx1 - v.1 * hx2
  have h2 : (x.2 - y.2) * (u.1 * v.2 - u.2 * v.1) = 0 := by
    linear_combination -u.2 * hx1 + u.1 * hx2
  have hf : x.1 = y.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdet)
  have hs : x.2 = y.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hdet)
  exact Prod.ext hf hs

private lemma tiles_of_translate {a v : Lattice} {B : Finset Lattice}
    (h : TilesByTranslation ({0, v} : Finset Lattice) B) :
    TilesByTranslation ({a, a + v} : Finset Lattice) B := by
  rcases h with ⟨shifts, hdisj, hun⟩
  refine ⟨shifts.image (fun t => t - a), ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    rw [Finset.mem_coe, Finset.mem_image] at ht1 ht2
    rcases ht1 with ⟨s1, hs1, rfl⟩
    rcases ht2 with ⟨s2, hs2, rfl⟩
    have hsne : s1 ≠ s2 := fun h => hne (by subst h; rfl)
    have h12 := hdisj (Finset.mem_coe.mpr hs1) (Finset.mem_coe.mpr hs2) hsne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases hx1 with ⟨y1, hy1, rfl⟩
    rcases hx2 with ⟨y2, hy2, hy_eq⟩
    dsimp only at hy_eq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
    have hp1 : s1 - a + y1 ∈ (fun z => s1 + z) '' (({0, v} : Finset Lattice) : Set Lattice) := by
      rcases hy1 with hy0 | hyv
      · rw [hy0]; exact ⟨0, by simp, by ext <;> simp⟩
      · rw [hyv]; exact ⟨v, by simp, by ext <;> simp <;> omega⟩
    have hp2 : s2 - a + y2 ∈ (fun z => s2 + z) '' (({0, v} : Finset Lattice) : Set Lattice) := by
      rcases hy2 with hy0 | hyv
      · rw [hy0]; exact ⟨0, by simp, by ext <;> simp⟩
      · rw [hyv]; exact ⟨v, by simp, by ext <;> simp <;> omega⟩
    rw [hy_eq] at hp2
    exact Set.disjoint_left.mp h12 hp1 hp2
  · rw [hun]
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, y, hy, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
      refine Set.mem_iUnion₂.mpr ⟨s - a, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨s, hs, rfl⟩
      · rcases hy with hy0 | hyv
        · rw [hy0]; exact ⟨a, by simp, by ext <;> simp⟩
        · rw [hyv]; exact ⟨a + v, by simp, by ext <;> simp <;> omega⟩
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, y, hy, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at ht
      rcases ht with ⟨s, hs, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
      refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
      rcases hy with hy0 | hyv
      · rw [hy0]; exact ⟨0, by simp, by ext <;> simp⟩
      · rw [hyv]; exact ⟨v, by simp, by ext <;> simp <;> omega⟩

private lemma tiles_map_linear {f : Lattice → Lattice}
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_inj : Function.Injective f)
    {D B : Finset Lattice} (h : TilesByTranslation D B) :
    TilesByTranslation (D.image f) (B.image f) := by
  rcases h with ⟨shifts, hdisj, hun⟩
  refine ⟨shifts.image f, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    rw [Finset.mem_coe, Finset.mem_image] at ht1 ht2
    rcases ht1 with ⟨s1, hs1, rfl⟩
    rcases ht2 with ⟨s2, hs2, rfl⟩
    have hsne : s1 ≠ s2 := fun h => hne (congrArg f h)
    have h12 := hdisj (Finset.mem_coe.mpr hs1) (Finset.mem_coe.mpr hs2) hsne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases hx1 with ⟨y1, hy1, rfl⟩
    rcases hx2 with ⟨y2, hy2, hy_eq⟩
    dsimp only at hy_eq
    rw [Finset.mem_coe, Finset.mem_image] at hy1 hy2
    rcases hy1 with ⟨z1, hz1, rfl⟩
    rcases hy2 with ⟨z2, hz2, rfl⟩
    rw [← hf_add, ← hf_add] at hy_eq
    have hz_eq := hf_inj hy_eq
    have hp1 : s1 + z1 ∈ (fun w => s1 + w) '' (D : Set Lattice) := ⟨z1, hz1, rfl⟩
    have hp2 : s1 + z1 ∈ (fun w => s2 + w) '' (D : Set Lattice) := ⟨z2, hz2, hz_eq⟩
    exact Set.disjoint_left.mp h12 hp1 hp2
  · rw [Finset.coe_image, hun]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, y, hy, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨f s, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hs),
        f y, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hy), (hf_add s y).symm⟩
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, y, hy, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at ht hy
      rcases ht with ⟨s, hs, rfl⟩
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨s + z, Set.mem_iUnion₂.mpr ⟨s, hs, z, hz, rfl⟩, hf_add s z⟩

private lemma tiles_horiz_rect {d L : ℕ} (hd : 0 < d) (hdL : d ∣ L) :
    TilesByTranslation ({(0, 0), ((d : ℤ), 0)} : Finset Lattice)
      (Finset.Ico (0 : ℤ) (2 * L) ×ˢ Finset.Ico (0 : ℤ) (2 * L)) := by
  let Sx : Finset ℤ :=
    (Finset.Ico (0 : ℤ) (2 * L)).filter (fun x => x % (2 * (d : ℤ)) < d)
  let shifts : Finset Lattice := Sx ×ˢ Finset.Ico (0 : ℤ) (2 * L)
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have h2d_pos : (0 : ℤ) < 2 * d := by omega
  have hdiv : ∀ x : ℤ, 2 * (d : ℤ) * (x / (2 * (d : ℤ))) + x % (2 * (d : ℤ)) = x := by
    intro x
    exact Int.mul_ediv_add_emod x (2 * (d : ℤ))
  refine ⟨shifts, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    rw [Finset.mem_coe] at ht1 ht2
    rcases Finset.mem_product.mp ht1 with ⟨hx1, _⟩
    rcases Finset.mem_product.mp ht2 with ⟨hx2, _⟩
    rcases Finset.mem_filter.mp hx1 with ⟨_, hm1⟩
    rcases Finset.mem_filter.mp hx2 with ⟨_, hm2⟩
    refine Set.disjoint_left.mpr fun p hp1 hp2 => ?_
    rcases hp1 with ⟨z1, hz1, rfl⟩
    rcases hp2 with ⟨z2, hz2, hz_eq⟩
    dsimp only at hz_eq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have hmod_add : ∀ x : ℤ, x % (2 * (d : ℤ)) < d →
        (x + d) % (2 * (d : ℤ)) = x % (2 * (d : ℤ)) + d := by
      intro x hx
      have hdx := hdiv x
      have hr0 : 0 ≤ x % (2 * (d : ℤ)) := Int.emod_nonneg x (by omega)
      calc (x + d) % (2 * (d : ℤ))
          = ((x % (2 * (d : ℤ)) + d) + 2 * (d : ℤ) * (x / (2 * (d : ℤ)))) % (2 * (d : ℤ)) := by
              congr 1; linarith
        _ = (x % (2 * (d : ℤ)) + d) % (2 * (d : ℤ)) := Int.add_mul_emod_self_left _ _ _
        _ = x % (2 * (d : ℤ)) + d := Int.emod_eq_of_lt (by omega) (by omega)
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · apply hne
      have hf := congrArg Prod.fst hz_eq
      have hs := congrArg Prod.snd hz_eq
      change t2.1 + 0 = t1.1 + 0 at hf
      change t2.2 + 0 = t1.2 + 0 at hs
      ext <;> omega
    · have hf := congrArg Prod.fst hz_eq
      change t2.1 + (d : ℤ) = t1.1 + 0 at hf
      have hbad := hmod_add t2.1 hm2
      have hf' : t2.1 + d = t1.1 := by omega
      rw [hf'] at hbad
      have hr0 : 0 ≤ t2.1 % (2 * (d : ℤ)) := Int.emod_nonneg t2.1 (by omega)
      omega
    · have hf := congrArg Prod.fst hz_eq
      change t2.1 + 0 = t1.1 + (d : ℤ) at hf
      have hbad := hmod_add t1.1 hm1
      have hf' : t2.1 = t1.1 + d := by omega
      rw [← hf'] at hbad
      have hr0 : 0 ≤ t1.1 % (2 * (d : ℤ)) := Int.emod_nonneg t1.1 (by omega)
      omega
    · apply hne
      have hf := congrArg Prod.fst hz_eq
      have hs := congrArg Prod.snd hz_eq
      change t2.1 + (d : ℤ) = t1.1 + (d : ℤ) at hf
      change t2.2 + 0 = t1.2 + 0 at hs
      ext <;> omega
  · ext p
    constructor
    · intro hp
      rw [Finset.mem_coe, Finset.mem_product] at hp
      rcases hp with ⟨hp12, hp34⟩
      rw [Finset.mem_Ico] at hp12 hp34
      rcases hp12 with ⟨hp1, hp2⟩
      rcases hp34 with ⟨hp3, hp4⟩
      let q := p.1 / (2 * (d : ℤ))
      let r := p.1 % (2 * (d : ℤ))
      have hdx : 2 * (d : ℤ) * q + r = p.1 := hdiv p.1
      have hr0 : 0 ≤ r := Int.emod_nonneg p.1 (by omega)
      have hr_lt : r < 2 * (d : ℤ) := Int.emod_lt_of_pos p.1 h2d_pos
      have hq0 : 0 ≤ q := Int.ediv_nonneg hp1 (by omega)
      by_cases hr : r < d
      · refine Set.mem_iUnion₂.mpr ⟨(p.1, p.2), ?_, (0, 0), by simp, by ext <;> simp⟩
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
        exact ⟨⟨⟨hp1, hp2⟩, hr⟩, ⟨hp3, hp4⟩⟩
      · have hrd : (d : ℤ) ≤ r := by omega
        have hx'0 : 0 ≤ p.1 - d := by nlinarith
        have hx'L : p.1 - d < 2 * (L : ℤ) := by omega
        have hmod' : (p.1 - d) % (2 * (d : ℤ)) = r - d := by
          calc (p.1 - d) % (2 * (d : ℤ))
              = ((r - d) + 2 * (d : ℤ) * q) % (2 * (d : ℤ)) := by
                  congr 1; linarith
            _ = (r - d) % (2 * (d : ℤ)) := Int.add_mul_emod_self_left _ _ _
            _ = r - d := Int.emod_eq_of_lt (by omega) (by omega)
        refine Set.mem_iUnion₂.mpr ⟨(p.1 - d, p.2), ?_, ((d : ℤ), 0), by simp, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
          refine ⟨⟨⟨hx'0, hx'L⟩, ?_⟩, ⟨hp3, hp4⟩⟩
          change (p.1 - d) % (2 * (d : ℤ)) < d
          rw [hmod']
          omega
        · ext <;> simp
    · intro hp
      rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, z, hz, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico] at ht
      rcases ht with ⟨⟨⟨ht1_lo, ht1_hi⟩, _⟩, ⟨ht2_lo, ht2_hi⟩⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      rcases hz with rfl | rfl
      · exact ⟨⟨by change 0 ≤ t.1 + 0; omega, by change t.1 + 0 < 2 * (L : ℤ); omega⟩,
          ⟨by change 0 ≤ t.2 + 0; omega, by change t.2 + 0 < 2 * (L : ℤ); omega⟩⟩
      · rcases hdL with ⟨k, hk⟩
        have hLk : 2 * (L : ℤ) = 2 * (d : ℤ) * (k : ℤ) := by
          rw [hk]; push_cast; ring
        let q := t.1 / (2 * (d : ℤ))
        let r := t.1 % (2 * (d : ℤ))
        have hdx : 2 * (d : ℤ) * q + r = t.1 := hdiv t.1
        have hr0 : 0 ≤ r := Int.emod_nonneg t.1 (by omega)
        have hqk : 2 * (d : ℤ) * q < 2 * (d : ℤ) * (k : ℤ) := by linarith
        have hq_lt : q < (k : ℤ) := by nlinarith
        have hq_le : 2 * (d : ℤ) * (q + 1) ≤ 2 * (d : ℤ) * (k : ℤ) := by nlinarith
        have hhi : t.1 + (d : ℤ) < 2 * (L : ℤ) := by linarith
        exact ⟨⟨by change 0 ≤ t.1 + (d : ℤ); omega, by change t.1 + (d : ℤ) < 2 * (L : ℤ); exact hhi⟩,
          ⟨by change 0 ≤ t.2 + 0; omega, by change t.2 + 0 < 2 * (L : ℤ); omega⟩⟩

private lemma tiles_vert_rect {d L : ℕ} (hd : 0 < d) (hdL : d ∣ L) :
    TilesByTranslation ({(0, 0), (0, (d : ℤ))} : Finset Lattice)
      (Finset.Ico (0 : ℤ) (2 * L) ×ˢ Finset.Ico (0 : ℤ) (2 * L)) := by
  let swap : Lattice → Lattice := fun p => (p.2, p.1)
  have hswap_add : ∀ x y, swap (x + y) = swap x + swap y := fun _ _ => rfl
  have hswap_inj : Function.Injective swap := fun _ _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have h := tiles_map_linear hswap_add hswap_inj (tiles_horiz_rect hd hdL)
  have hD : ({(0, 0), ((d : ℤ), 0)} : Finset Lattice).image swap = {(0, 0), (0, (d : ℤ))} := by
    ext p
    simp [swap]
  have hR : (Finset.Ico (0 : ℤ) (2 * L) ×ˢ Finset.Ico (0 : ℤ) (2 * L)).image swap =
      Finset.Ico (0 : ℤ) (2 * L) ×ˢ Finset.Ico (0 : ℤ) (2 * L) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_product, swap]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩; exact ⟨hq2, hq1⟩
    · rintro ⟨hp1, hp2⟩; exact ⟨(p.2, p.1), ⟨hp2, hp1⟩, rfl⟩
  rw [hD, hR] at h
  exact h

private lemma tiles_of_finset_check (D B shifts : Finset Lattice)
    (hdisj : ∀ t1 ∈ shifts, ∀ t2 ∈ shifts,
      t1 ≠ t2 → D.image (t1 + ·) ∩ D.image (t2 + ·) = ∅)
    (hun : shifts.biUnion (fun t => D.image (t + ·)) = B) :
    TilesByTranslation D B := by
  refine ⟨shifts, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    change Disjoint ((fun x => t1 + x) '' (D : Set Lattice))
      ((fun x => t2 + x) '' (D : Set Lattice))
    rw [← Finset.coe_image, ← Finset.coe_image, Finset.disjoint_coe]
    exact Finset.disjoint_iff_inter_eq_empty.mpr (hdisj t1 ht1 t2 ht2 hne)
  · rw [← hun, Finset.coe_biUnion]
    simp

private def triB0 : Finset Lattice :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2),
   (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)}

private def triS0 : Finset Lattice :=
  {(0, 0), (0, 1), (1, 2), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3)}

private def triS1 : Finset Lattice :=
  {(0, 0), (1, 0), (1, 2), (2, 1), (2, 3), (3, 1), (3, 3), (4, 2)}

private def triS2 : Finset Lattice :=
  {(0, 0), (0, 1), (1, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)}

private lemma tiles_tri0 :
    TilesByTranslation ({(0, 0), (1, 0)} : Finset Lattice) triB0 := by
  apply tiles_of_finset_check _ _ triS0 <;> decide

private lemma tiles_tri1 :
    TilesByTranslation ({(0, 0), (0, 1)} : Finset Lattice) triB0 := by
  apply tiles_of_finset_check _ _ triS1 <;> decide

private lemma tiles_tri2 :
    TilesByTranslation ({(0, 0), (1, 1)} : Finset Lattice) triB0 := by
  apply tiles_of_finset_check _ _ triS2 <;> decide

theorem OMA.solution : OMA.R_mo_425311_R1.H2 := by
  intro n D hcases
  rcases hcases with hdir | hsub | htri
  · rcases hdir with ⟨u, v, hdet, hdir⟩
    choose a b d hd_pos hD_eq hdiff using hdir
    let L : ℕ := ∏ i : Fin n, d i
    have hL_pos : 0 < L := Finset.prod_pos fun i _ => hd_pos i
    let R : Finset Lattice := Finset.Ico (0 : ℤ) (2 * L) ×ˢ Finset.Ico (0 : ℤ) (2 * L)
    have hR_ne : R.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩⟩
    refine ⟨R.image (linear u v), hR_ne.image _, fun i => ?_⟩
    have hd_dvd : d i ∣ L := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hD_tr : D i = {a i, a i + (b i - a i)} := by
      rw [hD_eq i, add_sub_cancel]
    rw [hD_tr]
    rcases hdiff i with h1 | h2
    · rw [h1]
      have ht := tiles_map_linear (linear_add u v) (linear_inj hdet) (tiles_horiz_rect (hd_pos i) hd_dvd)
      have h0 : ({(0, 0), ((d i : ℤ), 0)} : Finset Lattice).image (linear u v) =
          {0, linear u v ((d i : ℤ), 0)} := by
        ext p
        have hz : linear u v (0, 0) = 0 := by ext <;> simp [linear]
        simp [hz]
      rw [h0] at ht
      exact tiles_of_translate ht
    · rw [h2]
      have ht := tiles_map_linear (linear_add u v) (linear_inj hdet) (tiles_vert_rect (hd_pos i) hd_dvd)
      have h0 : ({(0, 0), (0, (d i : ℤ))} : Finset Lattice).image (linear u v) =
          {0, linear u v (0, (d i : ℤ))} := by
        ext p
        have hz : linear u v (0, 0) = 0 := by ext <;> simp [linear]
        simp [hz]
      rw [h0] at ht
      exact tiles_of_translate ht
  · rcases hsub with ⟨a, b, hD_eq, hinj⟩
    let sumS : Finset (Fin n) → Lattice := fun s => ∑ j ∈ s, (b j - a j)
    let B : Finset Lattice := (Finset.univ : Finset (Finset (Fin n))).image sumS
    refine ⟨B, ⟨sumS ∅, Finset.mem_image.mpr ⟨∅, Finset.mem_univ ∅, rfl⟩⟩, fun i => ?_⟩
    let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => i ∉ s)
    refine ⟨S.image (fun s => sumS s - a i), ?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne
      rw [Finset.mem_coe, Finset.mem_image] at ht1 ht2
      rcases ht1 with ⟨s1, hs1, rfl⟩
      rcases ht2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_filter.mp hs1 with ⟨_, hi1⟩
      rcases Finset.mem_filter.mp hs2 with ⟨_, hi2⟩
      have hsne : s1 ≠ s2 := fun h => hne (by subst h; rfl)
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases hx1 with ⟨y1, hy1, rfl⟩
      rcases hx2 with ⟨y2, hy2, hy_eq⟩
      dsimp only at hy_eq
      rw [hD_eq i] at hy1 hy2
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      have eval1 : ∀ y, y = a i ∨ y = b i →
          (sumS s1 - a i + y = sumS s1) ∨ (sumS s1 - a i + y = sumS (insert i s1)) := by
        intro y hy
        rcases hy with rfl | rfl
        · left; ext <;> simp
        · right
          have hsum : sumS (insert i s1) = (b i - a i) + sumS s1 :=
            Finset.sum_insert hi1
          rw [hsum]
          ext <;> simp <;> omega
      have eval2 : ∀ y, y = a i ∨ y = b i →
          (sumS s2 - a i + y = sumS s2) ∨ (sumS s2 - a i + y = sumS (insert i s2)) := by
        intro y hy
        rcases hy with rfl | rfl
        · left; ext <;> simp
        · right
          have hsum : sumS (insert i s2) = (b i - a i) + sumS s2 :=
            Finset.sum_insert hi2
          rw [hsum]
          ext <;> simp <;> omega
      rcases eval1 y1 hy1 with h1 | h1 <;> rcases eval2 y2 hy2 with h2 | h2
      · rw [h1, h2] at hy_eq
        exact hsne (hinj hy_eq).symm
      · rw [h1, h2] at hy_eq
        have heq := hinj hy_eq
        have : i ∈ s1 := heq ▸ Finset.mem_insert_self i s2
        exact hi1 this
      · rw [h1, h2] at hy_eq
        have heq := hinj hy_eq
        have : i ∈ s2 := heq.symm ▸ Finset.mem_insert_self i s1
        exact hi2 this
      · rw [h1, h2] at hy_eq
        have heq := hinj hy_eq
        have : s2 = s1 := by
          have := congrArg (fun s => Finset.erase s i) heq
          simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
        exact hsne this.symm
    · ext x
      constructor
      · intro hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨s, _, rfl⟩
        by_cases hi : i ∈ s
        · refine Set.mem_iUnion₂.mpr ⟨sumS (s.erase i) - a i, ?_, b i, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_image]
            exact ⟨s.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i s⟩, rfl⟩
          · rw [hD_eq i]; simp
          · have hsum : sumS (insert i (s.erase i)) = (b i - a i) + sumS (s.erase i) :=
              Finset.sum_insert (Finset.notMem_erase i s)
            rw [Finset.insert_erase hi] at hsum
            rw [hsum]
            ext <;> simp <;> omega
        · refine Set.mem_iUnion₂.mpr ⟨sumS s - a i, ?_, a i, ?_, by ext <;> simp⟩
          · rw [Finset.mem_coe, Finset.mem_image]
            exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          · rw [hD_eq i]; simp
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, y, hy, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at ht
        rcases ht with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨_, hi⟩
        rw [hD_eq i] at hy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_coe, Finset.mem_image]
        rcases hy with hy0 | hyv
        · rw [hy0]; exact ⟨s, Finset.mem_univ s, by ext <;> simp⟩
        · refine ⟨insert i s, Finset.mem_univ _, ?_⟩
          have hsum : sumS (insert i s) = (b i - a i) + sumS s :=
            Finset.sum_insert hi
          rw [hyv, hsum]
          ext <;> simp <;> omega
  · rcases htri with ⟨u, v, hdet, htri⟩
    choose a b d hD_eq hdiff using htri
    refine ⟨triB0.image (linear u v), ⟨linear u v (0, 0), Finset.mem_image.mpr
      ⟨(0, 0), by decide, rfl⟩⟩, fun i => ?_⟩
    have hD_tr : D i = {a i, a i + (b i - a i)} := by
      rw [hD_eq i, add_sub_cancel]
    rw [hD_tr, hdiff i]
    have hz : linear u v (0, 0) = 0 := by ext <;> simp [linear]
    have hdi : d i = 0 ∨ d i = 1 ∨ d i = 2 := by omega
    rcases hdi with hdi | hdi | hdi <;> rw [hdi]
    · have ht := tiles_map_linear (linear_add u v) (linear_inj hdet) tiles_tri0
      have h0 : ({(0, 0), (1, 0)} : Finset Lattice).image (linear u v) =
          {0, linear u v (![(1, 0), (0, 1), (1, 1)] 0)} := by
        ext p; simp [hz]
      rw [h0] at ht
      exact tiles_of_translate ht
    · have ht := tiles_map_linear (linear_add u v) (linear_inj hdet) tiles_tri1
      have h0 : ({(0, 0), (0, 1)} : Finset Lattice).image (linear u v) =
          {0, linear u v (![(1, 0), (0, 1), (1, 1)] 1)} := by
        ext p; simp [hz]
      rw [h0] at ht
      exact tiles_of_translate ht
    · have ht := tiles_map_linear (linear_add u v) (linear_inj hdet) tiles_tri2
      have h0 : ({(0, 0), (1, 1)} : Finset Lattice).image (linear u v) =
          {0, linear u v (![(1, 0), (0, 1), (1, 1)] 2)} := by
        ext p; simp [hz]
      rw [h0] at ht
      exact tiles_of_translate ht
