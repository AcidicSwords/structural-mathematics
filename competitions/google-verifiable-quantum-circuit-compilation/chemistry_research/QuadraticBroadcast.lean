import Mathlib

namespace QuantumCompetition.QuadraticBroadcast

/-- The exact coefficient identity used by simultaneous low-bit broadcasts.
    In ZMod 2 the linear diagonal terms can be cancelled by CNOTs. -/
theorem expand_product {R : Type*} [CommSemiring R]
    (x₀ x₁ x₂ x₃ u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : R)
    (h₀ : x₀ * x₀ = x₀) (h₁ : x₁ * x₁ = x₁)
    (h₂ : x₂ * x₂ = x₂) (h₃ : x₃ * x₃ = x₃) :
    (u₀*x₀ + u₁*x₁ + u₂*x₂ + u₃*x₃) *
      (v₀*x₀ + v₁*x₁ + v₂*x₂ + v₃*x₃) =
      u₀*v₀*x₀ + u₁*v₁*x₁ + u₂*v₂*x₂ + u₃*v₃*x₃ +
      (u₀*v₁ + u₁*v₀)*x₀*x₁ +
      (u₀*v₂ + u₂*v₀)*x₀*x₂ +
      (u₀*v₃ + u₃*v₀)*x₀*x₃ +
      (u₁*v₂ + u₂*v₁)*x₁*x₂ +
      (u₁*v₃ + u₃*v₁)*x₁*x₃ +
      (u₂*v₃ + u₃*v₂)*x₂*x₃ := by
  calc
    _ = u₀*v₀*(x₀*x₀) + u₁*v₁*(x₁*x₁) +
        u₂*v₂*(x₂*x₂) + u₃*v₃*(x₃*x₃) +
        (u₀*v₁ + u₁*v₀)*x₀*x₁ +
        (u₀*v₂ + u₂*v₀)*x₀*x₂ +
        (u₀*v₃ + u₃*v₀)*x₀*x₃ +
        (u₁*v₂ + u₂*v₁)*x₁*x₂ +
        (u₁*v₃ + u₃*v₁)*x₁*x₃ +
        (u₂*v₃ + u₃*v₂)*x₂*x₃ := by ring
    _ = _ := by rw [h₀, h₁, h₂, h₃]

#print axioms expand_product
end QuantumCompetition.QuadraticBroadcast
