import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_80534
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [3, 18]⟩, ⟨.and, [8, 19]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 21]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [16, 23]⟩, ⟨.and, [10, 24]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [20, 27]⟩, ⟨.or, [22, 28]⟩, ⟨.or, [25, 29]⟩, ⟨.or, [26, 30]⟩], 31⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39564057878 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_80534

theorem PEqualNP.Outside.L_meta_80534 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39564057878 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_80534.checked
