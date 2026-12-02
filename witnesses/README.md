# Certified Witnesses (`T1`–`T3` Only)

Store only independently verified witnesses here as `<witness-id>.json`.
Every file must include:
- Evidence tier (`T1`, `T2`, or `T3`),
- Parameter values in 15D/21D,
- Explicit lift to standard reactions (out of the 49-reaction universe),
- Steady-state coordinates, Jacobian determinants, and **unscaled** ODE stability eigenvalues,
- Independent verification log / replay command.

See the [canonical index](INDEX.md) for the promoted witnesses and their replay commands. The JSON files store exact rates and interval endpoints as strings. The `reactions` array defines the physical ODE, and `parameters21` records its coefficient rows in reduction-spec order. The `lean` field identifies the associated theorem when available.
