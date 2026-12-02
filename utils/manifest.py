"""Minimal JSON manifest writer for reproducibility logs."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
from typing import Any


def write_manifest(
    run_dir: str | Path,
    *,
    project: str,
    track: str,
    command: str,
    seed: int | None = None,
    summary: dict[str, Any] | None = None,
    repo_root: str | Path | None = None,
    **_extra: Any,
) -> Path:
    out_dir = Path(run_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    payload = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "project": project,
        "track": track,
        "command": command,
        "seed": seed,
        "summary": summary or {},
    }
    path = out_dir / "manifest.json"
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    return path
