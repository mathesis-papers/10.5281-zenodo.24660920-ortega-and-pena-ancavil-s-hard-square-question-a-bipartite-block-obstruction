/-
SPDX-License-Identifier: Apache-2.0

Adaptation of the published Trureturing proof:
https://github.com/the-omega-institute/trureturing/blob/0ffae4bb87074a0953147ea7b93f346b64a5aff3/D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.lean
Original contribution: loning, commit 0ffae4bb87074a0953147ea7b93f346b64a5aff3, https://github.com/the-omega-institute/trureturing/pull/36656.
The original proof's simultaneous-nonvanishing and common-triple lemmas are
reused verbatim. The boundary calculation is adapted from independent sets
represented by sets to the admitted proposition's independent finsets. Its
three seam-admissibility conjuncts are checked directly.

Written manuscript: Haobo Ma and Wenlin Zhang, version 3, Theorem 1.
The ordered face equation and original width-two obstruction are due to
G. Ortega and E. Peña-Ancavil, arXiv:2611.06780v1, Eq. (2.2).

License: https://www.apache.org/licenses/LICENSE-2.0
The complete license text is retained in this contribution history at commit
8edc6027a4289edb7b33e1d8cd57a57fc6354c66.
-/
import Target

open scoped BigOperators

private def VanishesOn (Ω : Set ℂ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ p ∈ Ω, ∀ q ∈ Ω, F p q = 0

/-- Two nonzero holomorphic slices on a connected open domain are simultaneously nonzero
at some point of that domain. -/
private theorem simultaneous_nonzero {Ω : Set ℂ} (hopen : IsOpen Ω)
    (hconn : IsPreconnected Ω) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfne : ∃ z ∈ Ω, f z ≠ 0) (hgne : ∃ z ∈ Ω, g z ≠ 0) :
    ∃ z ∈ Ω, f z ≠ 0 ∧ g z ≠ 0 := by
  by_contra! h
  have hprod : ∀ z ∈ Ω, f z * g z = 0 := by
    intro z hz
    by_cases hfz : f z = 0
    · simp [hfz]
    · simp [h z hz hfz]
  rcases (hf.analyticOnNhd hopen).eq_zero_or_eq_zero_of_mul_eq_zero
      (hg.analyticOnNhd hopen) hprod hconn with hzero | hzero
  · obtain ⟨z, hz, hn⟩ := hfne
    exact hn (hzero z hz)
  · obtain ⟨z, hz, hn⟩ := hgne
    exact hn (hzero z hz)

private theorem common_triple {Ω : Set ℂ} (hopen : IsOpen Ω)
    (hconn : IsPreconnected Ω) (A B C : ℂ → ℂ → ℂ)
    (hAfirst : ∀ q ∈ Ω, DifferentiableOn ℂ (fun p => A p q) Ω)
    (hAsecond : ∀ p ∈ Ω, DifferentiableOn ℂ (A p) Ω)
    (hBfirst : ∀ r ∈ Ω, DifferentiableOn ℂ (fun p => B p r) Ω)
    (hBsecond : ∀ p ∈ Ω, DifferentiableOn ℂ (B p) Ω)
    (hCfirst : ∀ r ∈ Ω, DifferentiableOn ℂ (fun q => C q r) Ω)
    (hCsecond : ∀ q ∈ Ω, DifferentiableOn ℂ (C q) Ω)
    (hA : ¬ VanishesOn Ω A) (hB : ¬ VanishesOn Ω B) (hC : ¬ VanishesOn Ω C) :
    ∃ p ∈ Ω, ∃ q ∈ Ω, ∃ r ∈ Ω, A p q * B p r * C q r ≠ 0 := by
  unfold VanishesOn at hA hB hC
  push_neg at hA hB hC
  obtain ⟨p₀, hp₀, q₀, hq₀, hA₀⟩ := hA
  obtain ⟨p₁, hp₁, r₁, hr₁, hB₁⟩ := hB
  obtain ⟨q₂, hq₂, r₂, hr₂, hC₂⟩ := hC
  obtain ⟨p, hp, hAp, hBp⟩ := simultaneous_nonzero hopen hconn
    (hAfirst q₀ hq₀) (hBfirst r₁ hr₁) ⟨p₀, hp₀, hA₀⟩ ⟨p₁, hp₁, hB₁⟩
  obtain ⟨r, hr, hBr, hCr⟩ := simultaneous_nonzero hopen hconn
    (hBsecond p hp) (hCsecond q₂ hq₂) ⟨r₁, hr₁, hBp⟩ ⟨r₂, hr₂, hC₂⟩
  obtain ⟨q, hq, hAq, hCq⟩ := simultaneous_nonzero hopen hconn
    (hAsecond p hp) (hCfirst r hr) ⟨q₀, hq₀, hAp⟩ ⟨q₂, hq₂, hCr⟩
  exact ⟨p, hp, q, hq, r, hr, mul_ne_zero (mul_ne_zero hAq hBr) hCq⟩

private theorem ortega_published_exact_target : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro X _ G S Ω hΩ hopen hconn
  intro Independent Height heightFintype emptyHeight singletonHeight
    H V Admissible Family SeparatelyHolomorphic VerticalVanishing FaceIdentity
  letI : Fintype Height := heightFintype
  intro P Q R ρ hPa hQa hRa hP hQ hρ heq L M x hLM hcover hx hseam
  -- The three admissibility checks use the fixed seam and column definitions.
  have hHleft (a : Height) : H emptyHeight a := by
    intro i hi j hj
    change i ∈ (∅ : Finset X) at hi
    exact (Finset.notMem_empty i hi).elim
  have hHright (a : Height) : H a emptyHeight := by
    intro i hi j hj
    change j ∈ (∅ : Finset X) at hj
    exact (Finset.notMem_empty j hj).elim
  have hVleft (a : Height) : V emptyHeight a := by
    change Disjoint (∅ : Finset X) a.val
    simp
  have hVright (a : Height) : V a emptyHeight := by
    change Disjoint a.val (∅ : Finset X)
    simp
  have hVmarkedM : V (singletonHeight x) M := by
    change Disjoint ({x} : Finset X) M.val
    exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hLM hx)
  refine ⟨⟨hHright L, hHleft M, hVright L, hVleft M⟩,
    ⟨hHleft L, hHright L, hVleft L, hVright L⟩,
    ⟨hseam, hHleft M, hVright L, hVmarkedM⟩, ?_⟩
  -- The published obstruction uses only the vertical support of P and Q.
  have hempty {g : Height} (hgM : V g M) (hLg : V L g) : g = emptyHeight := by
    apply Subtype.ext
    change g.val = (∅ : Finset X)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases hcover y with hL | hM
    · exact Finset.disjoint_left.mp hLg hL hy
    · exact Finset.disjoint_left.mp hgM hy hM
  have hHit : ¬ V L (singletonHeight x) := by
    intro hd
    have hd' : Disjoint L.val ({x} : Finset X) := hd
    exact Finset.disjoint_left.mp hd' hx (Finset.mem_singleton_self x)
  let A : ℂ → ℂ → ℂ := fun p q => P p q L emptyHeight emptyHeight M
  let B : ℂ → ℂ → ℂ := fun p r => Q p r emptyHeight L L emptyHeight
  let C : ℂ → ℂ → ℂ := fun q r => R q r L (singletonHeight x) emptyHeight M
  change VanishesOn Ω A ∨ VanishesOn Ω B ∨ VanishesOn Ω C
  by_cases hA : VanishesOn Ω A
  · exact Or.inl hA
  by_cases hB : VanishesOn Ω B
  · exact Or.inr (Or.inl hB)
  by_cases hC : VanishesOn Ω C
  · exact Or.inr (Or.inr hC)
  obtain ⟨p, hp, q, hq, r, hr, hn⟩ :=
    common_triple hopen hconn.isPreconnected A B C
      (fun q hq => (hPa L emptyHeight emptyHeight M).1 q hq)
      (fun p hp => (hPa L emptyHeight emptyHeight M).2 p hp)
      (fun r hr => (hQa emptyHeight L L emptyHeight).1 r hr)
      (fun p hp => (hQa emptyHeight L L emptyHeight).2 p hp)
      (fun r hr => (hRa L (singletonHeight x) emptyHeight M).1 r hr)
      (fun q hq => (hRa L (singletonHeight x) emptyHeight M).2 q hq)
      hA hB hC
  -- Specialize equation (2.2) at the manuscript's boundary (0,M,{x},L,0,L).
  have hleft :
      (∑ g : Height, P p q L g emptyHeight M * Q p r emptyHeight L L g *
        R q r L (singletonHeight x) g M) =
      A p q * B p r * C q r := by
    refine Finset.sum_eq_single_of_mem emptyHeight (Finset.mem_univ _) ?_
    intro g _ hg
    by_cases hgM : V g M
    · have hLg : ¬ V L g := fun h => hg (hempty hgM h)
      have hz := hQ p hp r hr emptyHeight L L g (Or.inr hLg)
      simp [hz]
    · have hz := hP p hp q hq L g emptyHeight M (Or.inr hgM)
      simp [hz]
  have hright :
      (∑ g : Height, R q r emptyHeight g L emptyHeight *
        Q p r g (singletonHeight x) emptyHeight M *
        P p q emptyHeight L g (singletonHeight x)) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    have hz := hP p hp q hq emptyHeight L g (singletonHeight x) (Or.inr hHit)
    simp [hz]
  have he := heq p hp q hq r hr emptyHeight M (singletonHeight x) L emptyHeight L
  change
    (∑ g : Height, P p q L g emptyHeight M * Q p r emptyHeight L L g *
      R q r L (singletonHeight x) g M) =
    ρ p q r * (∑ g : Height, R q r emptyHeight g L emptyHeight *
      Q p r g (singletonHeight x) emptyHeight M *
      P p q emptyHeight L g (singletonHeight x)) at he
  exact (hn (by simpa only [hleft, hright, mul_zero] using he)).elim

theorem wishpool_solution : wishpool_target_prop :=
  ortega_published_exact_target
