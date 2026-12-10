# Spencer Discrepancy Constant (`C_10c`)

Lean 4.36.0 (+ Mathlib v4.36.0) formalizations of bounds on the Spencer discrepancy constant $C_{10c}$ ([`teorth/optimizationproblems` constant `10c`](https://teorth.github.io/optimizationproblems/constants/10c.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{10c} \le 1157 / 400 = 2.8925$ (all $n \ge 1$) | `C10c.c10c_spencer_upper_bound` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License & Text/Data Mining Notice

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

**TDM Notice:** Pursuant to Article 4(3) of Directive (EU) 2019/790, all rights for text and data mining (TDM) are reserved.
