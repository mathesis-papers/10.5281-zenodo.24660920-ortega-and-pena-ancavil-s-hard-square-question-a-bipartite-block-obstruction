import Mathlib

open scoped BigOperators

-- Written bipartite criterion of Haobo Ma and Wenlin Zhang.
-- The ordered face identity and the original two-site obstruction are due to
-- G. Ortega and E. Peña-Ancavil, arXiv:2611.06780v1.
-- The manuscript reports a pinned Lean proof of the straight common-support corollary.
def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (X : Type) [Fintype X] (G : SimpleGraph X)
      (S : Set (X × X)) (Ω : Set ℂ),
      Ω.Nonempty → IsOpen Ω → IsConnected Ω →
      let Independent : Finset X → Prop :=
        fun a => ∀ i ∈ a, ∀ j ∈ a, ¬ G.Adj i j
      let Height := {a : Finset X // Independent a}
      letI : Fintype Height := Fintype.ofFinite Height
      let emptyHeight : Height := ⟨∅, by simp [Independent]⟩
      let singletonHeight : X → Height := fun x =>
        ⟨{x}, by
          intro i hi j hj
          have hi' : i = x := Finset.mem_singleton.mp hi
          have hj' : j = x := Finset.mem_singleton.mp hj
          subst i
          subst j
          exact G.loopless.irrefl x⟩
      let H : Height → Height → Prop :=
        fun a b => ∀ i ∈ a.val, ∀ j ∈ b.val, (i, j) ∉ S
      let V : Height → Height → Prop :=
        fun a b => Disjoint a.val b.val
      let Admissible : Height → Height → Height → Height → Prop :=
        fun a b c d => H a b ∧ H c d ∧ V a c ∧ V b d
      let Family := ℂ → ℂ → Height → Height → Height → Height → ℂ
      let SeparatelyHolomorphic : Family → Prop := fun W =>
        ∀ a b c d : Height,
          (∀ v ∈ Ω, DifferentiableOn ℂ (fun u => W u v a b c d) Ω) ∧
          (∀ u ∈ Ω, DifferentiableOn ℂ (fun v => W u v a b c d) Ω)
      let VerticalVanishing : Family → Prop := fun W =>
        ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ a b c d : Height,
          (¬ V a c ∨ ¬ V b d) → W u v a b c d = 0
      let FaceIdentity : Family → Family → Family → (ℂ → ℂ → ℂ → ℂ) → Prop :=
        fun P Q R ρ =>
          ∀ p ∈ Ω, ∀ q ∈ Ω, ∀ r ∈ Ω, ∀ a b c d e f : Height,
            (∑ g : Height, P p q f g a b * Q p r e d f g * R q r d c g b) =
              ρ p q r *
                (∑ g : Height, R q r e g f a * Q p r g c a b * P p q e d g c)
      ∀ (P Q R : Family) (ρ : ℂ → ℂ → ℂ → ℂ),
        SeparatelyHolomorphic P →
        SeparatelyHolomorphic Q →
        SeparatelyHolomorphic R →
        VerticalVanishing P →
        VerticalVanishing Q →
        (∀ p ∈ Ω, ∀ q ∈ Ω, ∀ r ∈ Ω, ρ p q r ≠ 0) →
        FaceIdentity P Q R ρ →
        ∀ (L M : Height) (x : X),
          Disjoint L.val M.val →
          (∀ y : X, y ∈ L.val ∨ y ∈ M.val) →
          x ∈ L.val →
          H L (singletonHeight x) →
          Admissible L emptyHeight emptyHeight M ∧
          Admissible emptyHeight L L emptyHeight ∧
          Admissible L (singletonHeight x) emptyHeight M ∧
          ((∀ u ∈ Ω, ∀ v ∈ Ω, P u v L emptyHeight emptyHeight M = 0) ∨
           (∀ u ∈ Ω, ∀ v ∈ Ω, Q u v emptyHeight L L emptyHeight = 0) ∨
           (∀ u ∈ Ω, ∀ v ∈ Ω, R u v L (singletonHeight x) emptyHeight M = 0))
