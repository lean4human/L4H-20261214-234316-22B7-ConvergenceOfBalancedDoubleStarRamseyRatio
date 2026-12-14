import Mathlib

def wishpool_target_prop : Prop :=
  let forces (a n : ℕ) : Prop :=
    ∀ χ : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 3),
      ∃ (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin a)) ↪ Fin n),
        let G : SimpleGraph (Fin n) := (χ.labelGraph c)ᶜ
        G.Adj (f (.inl false)) (f (.inl true)) ∧
        (∀ i : Fin a, G.Adj (f (.inl false)) (f (.inr (.inl i)))) ∧
        (∀ i : Fin a, G.Adj (f (.inl true)) (f (.inr (.inr i))))
  ∃ R : ℕ → ℕ,
    (∀ a : ℕ, 1 ≤ a → IsLeast {n : ℕ | forces a n} (R a)) ∧
    let L : ℝ := sSup ((fun m : ℕ => (↑(R (m - 1) - 1) : ℝ) / (m : ℝ)) '' Set.Ici 2)
    Filter.Tendsto (fun a : ℕ => (R a : ℝ) / (a : ℝ)) Filter.atTop (nhds L) ∧
    L ∈ Set.Icc (2 : ℝ) 3
