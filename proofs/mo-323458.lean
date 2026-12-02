import OMAStatements.S_mo_323458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  intro G H _ _ _ _ q Z hZ hker hsurj hcont hopen hG0 hGl hGinv hHl g
  have h1 : (1 : G) ∈ connectedComponent (1 : G) := mem_connectedComponent
  have hqz : ∀ z ∈ Z, q z = 1 := fun z hz => by
    rw [← MonoidHom.mem_ker, hker]; exact hz
  constructor
  · intro hg
    have hmul : ∀ a ∈ connectedComponent (1 : G), ∀ b ∈ connectedComponent (1 : G),
        a * b ∈ connectedComponent (1 : G) := by
      intro a ha b hb
      have hc := (isPreconnected_connectedComponent (x := (1:G))).image (fun x => a * x)
        (hGl a).continuousOn
      have h := hc.subset_connectedComponent (⟨1, h1, by simp⟩ : a ∈ (fun x => a * x) '' _)
        ⟨b, hb, rfl⟩
      rwa [← connectedComponent_eq ha] at h
    have hinv : ∀ a ∈ connectedComponent (1 : G), a⁻¹ ∈ connectedComponent (1 : G) := by
      intro a ha
      have hc := (isPreconnected_connectedComponent (x := (1:G))).image (fun x => x⁻¹)
        hGinv.continuousOn
      have := hc.subset_connectedComponent (⟨1, h1, by simp⟩ : (1:G) ∈ (fun x : G => x⁻¹) '' _)
        ⟨a, ha, rfl⟩
      simpa using this
    let G0 : Subgroup G :=
      { carrier := connectedComponent (1 : G)
        mul_mem' := fun {a b} ha hb => hmul a ha b hb
        one_mem' := h1
        inv_mem' := fun {a} ha => hinv a ha }
    let S : Subgroup H := G0.map q
    have hSopen : IsOpen (S : Set H) := hopen _ hG0
    have hSclosed : IsClosed (S : Set H) := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨{y | x⁻¹ * y ∈ S}, ?_, ?_, ?_⟩
      · intro y hy hyS
        apply hx
        have := S.mul_mem hyS (S.inv_mem hy)
        simpa using this
      · exact hSopen.preimage (hHl x⁻¹)
      · show x⁻¹ * x ∈ S
        simp
    have hclo : IsClopen (S : Set H) := ⟨hSclosed, hSopen⟩
    have hsub := hclo.connectedComponent_subset (one_mem S : (1 : H) ∈ (S : Set H))
    obtain ⟨c, hc, hcg⟩ := hsub hg
    refine ⟨c, hc, c⁻¹ * g, ?_, by simp⟩
    rw [← hker]
    simp [MonoidHom.mem_ker, hcg]
  · rintro ⟨c, hc, z, hz, rfl⟩
    have : q (c * z) = q c := by simp [hqz z hz]
    rw [this]
    have hmap := (isPreconnected_connectedComponent (x := (1:G))).image q hcont.continuousOn
    have hqc : q c ∈ q '' connectedComponent (1 : G) := ⟨c, hc, rfl⟩
    have h1' : (1 : H) ∈ q '' connectedComponent (1 : G) := ⟨1, h1, by simp⟩
    exact hmap.subset_connectedComponent h1' hqc
