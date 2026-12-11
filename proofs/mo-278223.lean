import OMAStatements.S_mo_278223

open OMA.S_mo_278223

private def mulSet {G : Type*} [Group G] (s t : Set G) : Set G :=
  (fun p : G × G => p.1 * p.2) '' (s ×ˢ t)

private lemma finite_mulSet {G : Type*} [Group G] {s t : Set G}
    (hs : s.Finite) (ht : t.Finite) : (mulSet s t).Finite :=
  (hs.prod ht).image _

private lemma mul_mem_mulSet {G : Type*} [Group G] {s t : Set G} {a b : G}
    (ha : a ∈ s) (hb : b ∈ t) : a * b ∈ mulSet s t :=
  ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma almost_id {G : Type*} [Group G] : Almost (id : G → G) := by
  unfold Almost
  apply (Set.finite_singleton (1 : G)).subset
  rintro z ⟨p, rfl⟩
  simp

private lemma almost_const {G : Type*} [Group G] (a : G) :
    Almost (fun _ : G => a) := by
  unfold Almost
  apply (Set.finite_singleton a⁻¹).subset
  rintro z ⟨p, rfl⟩
  simp [mul_assoc]

private lemma almost_comp {G : Type*} [Group G] {f g : G → G}
    (hf : Almost f) (hg : Almost g) : Almost (f ∘ g) := by
  let Df : Set G := Set.range fun p : G × G =>
    f (p.1 * p.2) * (f p.1 * f p.2)⁻¹
  let Dg : Set G := Set.range fun p : G × G =>
    g (p.1 * p.2) * (g p.1 * g p.2)⁻¹
  have hDf : Df.Finite := hf
  have hDg : Dg.Finite := hg
  let K : Set G := mulSet (mulSet Df (f '' Dg)) Df
  have hK : K.Finite :=
    finite_mulSet (finite_mulSet hDf (hDg.image f)) hDf
  unfold Almost
  apply hK.subset
  rintro out ⟨p, rfl⟩
  let d := g (p.1 * p.2) * (g p.1 * g p.2)⁻¹
  let e1 := f (d * (g p.1 * g p.2)) * (f d * f (g p.1 * g p.2))⁻¹
  let e2 := f (g p.1 * g p.2) * (f (g p.1) * f (g p.2))⁻¹
  have hd : d * (g p.1 * g p.2) = g (p.1 * p.2) := by
    dsimp [d]
    group
  have hd_mem : d ∈ Dg := ⟨p, rfl⟩
  have he1 : e1 ∈ Df := ⟨(d, g p.1 * g p.2), rfl⟩
  have he2 : e2 ∈ Df := ⟨(g p.1, g p.2), rfl⟩
  have hfd : f d ∈ f '' Dg := ⟨d, hd_mem, rfl⟩
  have heq :
      f (g (p.1 * p.2)) * (f (g p.1) * f (g p.2))⁻¹ = (e1 * f d) * e2 := by
    rw [← hd]
    dsimp [e1, e2]
    group
  change f (g (p.1 * p.2)) * (f (g p.1) * f (g p.2))⁻¹ ∈ K
  rw [heq]
  exact mul_mem_mulSet (mul_mem_mulSet he1 hfd) he2

theorem OMA.solution : type_of% @OMA.S_mo_278223.main := by
  intro G _
  refine ⟨fun _ _ hf hg => almost_comp hf hg, ?_⟩
  constructor
  · intro hprod
    have hright (a : G) : Almost (fun x : G => x * a) := by
      simpa using hprod (id : G → G) (fun _ : G => a) almost_id (almost_const a)
    have hsq : Almost (fun x : G => x * x) := by
      simpa using hprod (id : G → G) (id : G → G) almost_id almost_id
    have hconj (t : G) : (Set.range fun x : G => x * t * x⁻¹).Finite := by
      have hr := hright t⁻¹
      unfold Almost at hr
      apply hr.subset
      rintro z ⟨x, rfl⟩
      refine ⟨(x, 1), ?_⟩
      dsimp
      group
    let E : Set G := Set.range fun p : G × G =>
      (p.1 * p.2) * (p.1 * p.2) * ((p.1 * p.1) * (p.2 * p.2))⁻¹
    have hE : E.Finite := hsq
    let K : Set G := ⋃ e ∈ E, Set.range fun z : G => z * e * z⁻¹
    have hK : K.Finite := by
      dsimp [K]
      exact hE.biUnion fun e _ => hconj e
    apply hK.subset
    rintro c ⟨⟨a, b⟩, rfl⟩
    have he : b * (a * b * a⁻¹ * b⁻¹) * b⁻¹ ∈ E := by
      refine ⟨(b, a), ?_⟩
      group
    refine Set.mem_iUnion.2 ⟨b * (a * b * a⁻¹ * b⁻¹) * b⁻¹, ?_⟩
    refine Set.mem_iUnion.2 ⟨he, ?_⟩
    refine ⟨b⁻¹, ?_⟩
    group
  · intro hcomm f g hf hg
    let Df : Set G := Set.range fun p : G × G =>
      f (p.1 * p.2) * (f p.1 * f p.2)⁻¹
    let Dg : Set G := Set.range fun p : G × G =>
      g (p.1 * p.2) * (g p.1 * g p.2)⁻¹
    let C : Set G := Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹
    have hDf : Df.Finite := hf
    have hDg : Dg.Finite := hg
    have hC : C.Finite := hcomm
    let K : Set G := mulSet (mulSet (mulSet (mulSet Df C) C) Dg) C
    have hK : K.Finite :=
      finite_mulSet
        (finite_mulSet
          (finite_mulSet (finite_mulSet hDf hC) hC) hDg) hC
    unfold Almost
    apply hK.subset
    rintro out ⟨p, rfl⟩
    let e := f (p.1 * p.2) * (f p.1 * f p.2)⁻¹
    let k := g (p.1 * p.2) * (g p.1 * g p.2)⁻¹
    let v := f p.2 * k * (f p.2)⁻¹ * k⁻¹
    let w := f p.2 * g p.1 * (f p.2)⁻¹ * (g p.1)⁻¹
    let z := v * k * w
    let u := f p.1 * z * (f p.1)⁻¹ * z⁻¹
    have he : e ∈ Df := ⟨p, rfl⟩
    have hk : k ∈ Dg := ⟨p, rfl⟩
    have hu : u ∈ C := ⟨(f p.1, z), rfl⟩
    have hv : v ∈ C := ⟨(f p.2, k), rfl⟩
    have hw : w ∈ C := ⟨(f p.2, g p.1), rfl⟩
    have hfin : (((e * u) * v) * k) * w ∈ K :=
      mul_mem_mulSet
        (mul_mem_mulSet
          (mul_mem_mulSet (mul_mem_mulSet he hu) hv) hk) hw
    have heq :
        (f (p.1 * p.2) * g (p.1 * p.2)) *
            ((f p.1 * g p.1) * (f p.2 * g p.2))⁻¹ =
          (((e * u) * v) * k) * w := by
      dsimp [e, k, z, u, v, w]
      group
    change (f (p.1 * p.2) * g (p.1 * p.2)) *
      ((f p.1 * g p.1) * (f p.2 * g p.2))⁻¹ ∈ K
    rw [heq]
    exact hfin
